import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq008

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:5538. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e5062 [Identities X] (x y z u w : X) : ((K x (b (R (b y (1:X)) z u) (1:X)))*w) = (b (R (K y x) z u) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j w)) (e4766 y z u x))) (e2524 (b (R (b y (1:X)) z u) (1:X)) x w)))
theorem e5063 [Identities X] (x y z u w : X) : (b (R (K x y) z u) w) = ((R (K y x) z u)*w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e5048 y x z u))) (e5062 y x z u w)))
theorem e5064 [Identities X] (x y z u : X) : (b (R (K x y) z u) (1:X)) = (R (K y x) z u) :=
  (Eq.symm (e111 (R (K y x) z u) (b (R (K x y) z u) (1:X)) (Eq.symm (e5063 x y z u (1:X)))))
theorem e5065 [Identities X] (x y z : X) : (R (K x y) z (b z (1:X))) = (K x (R y z (b z (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5061 y x z)) (e5064 y x z (b z (1:X)))))
theorem e5066 [Identities X] (x y z : X) : (K x ((y*z)*(b z (1:X)))) = (R (K x y) z (b z (1:X))) :=
  (Eq.symm (Eq.trans (e5065 x y z) (congrArg (fun j : X => (K x j)) (Eq.symm (e314 y z)))))
theorem e5067 [Identities X] (x y z : X) : (K x (T ((b y (1:X))*(z*y)) y)) = (R (K x z) y (b y (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4914 x y (z*y)))) (e5066 x z y))
theorem e5068 [Identities X] (x y z u : X) : (x*(K y z)) = (u*x) → (K y (T z x)) = u :=
  fun h1 => (Eq.symm (e447 x (K y (T z x)) u (Eq.trans (congrArg (fun j : X => (x*j)) (e2594 y z x)) h1)))
theorem e5069 [Identities X] (x y z : X) : (K x ((s (1:X) y)*z)) = (K x ((b y (1:X))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3701 y z))) (e3218 x y ((b y (1:X))*z)))
theorem e5070 [Identities X] (x y : X) : (L (T x y) y (b y (1:X))) = ((s (1:X) y)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y (b y (1:X)))) (Eq.symm (e13 x y)))) (e1862 y (x*y)))
theorem e5071 [Identities X] (x y z u w : X) : (x*(K y (L (T z x) u w))) = ((K y (L z u w))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K y j))) (Eq.symm (e41 z x u w)))) (e2557 x y (L z u w)))
theorem e5072 [Identities X] (x y z : X) : (x*(K y ((s (1:X) x)*(z*x)))) = ((K y (L z x (b x (1:X))))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K y j))) (e5070 z x))) (e5071 x y z x (b x (1:X))))
theorem e5073 [Identities X] (x y z : X) : (x*(K y ((b x (1:X))*(z*x)))) = ((K y (L z x (b x (1:X))))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e5069 y x (z*x)))) (e5072 x y z))
theorem e5074 [Identities X] (x y z : X) : (K x (T ((b y (1:X))*(z*y)) y)) = (K x (L z y (b y (1:X)))) :=
  (e5068 y x ((b y (1:X))*(z*y)) (K x (L z y (b y (1:X)))) (e5073 y x z))
theorem e5075 [Identities X] (x y z : X) : (R (K x y) z (b z (1:X))) = (K x (L y z (b z (1:X)))) :=
  (Eq.trans (Eq.symm (e5067 x z y)) (e5074 x z y))
theorem e5076 [Identities X] (x y z : X) : (K x (R y z (b z (1:X)))) = (K x (L y z (b z (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5075 x y z)) (e5065 x y z)))
theorem e5077 [Identities X] (x y z u : X) : (K x (K y (L z u (b u (1:X))))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e5076 y z u))) (e4859 x y z u))
theorem e5078 [Identities X] (x y z u : X) : (K x (K y (L z (b u (1:X)) u))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e1803 z (b u (1:X)) u))) (e5077 x y z (b u (1:X))))
theorem e5079 [Identities X] (x y z u : X) : (K x (K (s y (b z (1:X))) u)) = (K x (K u (y*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4861 x u y z)) (e3184 x u (s y (b z (1:X))))))
theorem e5080 [Identities X] (x y z u : X) : (K x (K (s y (b z (1:X))) u)) = (K x (K (y*z) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5079 x y z u))) (e3184 x u (y*z)))
theorem e5081 [Identities X] (x y : X) : (s ((b x (1:X))*(x*y)) (b x (1:X))) = (L (s y (b x (1:X))) (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((b x (1:X))*j) (b x (1:X)))) (e244 x y))) (e332 (b x (1:X)) y (b x (1:X)) x))
theorem e5082 [Identities X] (x y z : X) : (K (b (L (s x (b y (1:X))) (b y (1:X)) y) (1:X)) z) = (K (b (T (y*x) (b y (1:X))) (1:X)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) z)) (e5081 y x))) (e3634 (b y (1:X)) (y*x) z))
theorem e5083 [Identities X] (x y z : X) : ((K x y)*(K x (K z y))) = (T (K x y) z) :=
  (Eq.symm (Eq.trans (e2349 (K x y) z) (congrArg (fun j : X => ((K x y)*j)) (e3183 x y z))))
theorem e5084 [Identities X] (x y z : X) : ((K x y)*(K x (K y z))) = (T (K x y) (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e3354 x z y))) (e5083 x y (b z (1:X))))
theorem e5085 [Identities X] (x y z : X) : (T (K x y) (b z (1:X))) = (T (K x y) z) :=
  (Eq.trans (Eq.symm (e5084 x y z)) (e2584 x y z))
theorem e5086 [Identities X] (x y z : X) : (K (b (T x (b y (1:X))) (1:X)) z) = (T (K (b x (1:X)) z) y) :=
  (Eq.trans (e2944 x (b y (1:X)) z) (e5085 (b x (1:X)) z y))
theorem e5087 [Identities X] (x y z : X) : (K (b (T x (b y (1:X))) (1:X)) z) = (K (b (T x y) (1:X)) z) :=
  (Eq.symm (Eq.trans (e2944 x y z) (Eq.symm (e5086 x y z))))
theorem e5088 [Identities X] (x y z : X) : (K (b (L (s x (b y (1:X))) (b y (1:X)) y) (1:X)) z) = (K (b (T (y*x) y) (1:X)) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e5082 x y z))) (e5087 (y*x) y z))
theorem e5089 [Identities X] (x y z u w : X) : (K (b (L (K x y) z u) (1:X)) w) = (L (K (K y x) w) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K j w) z u)) (e2399 x y))) (e2383 (K x y) w z u)))
theorem e5090 [Identities X] (x y z u w : X) : (K (b (L (K x y) z u) (1:X)) w) = (L (K y (K x w)) z u) :=
  (Eq.trans (e5089 x y z u w) (congrArg (fun j : X => (L j z u)) (e2589 y x w)))
theorem e5091 [Identities X] (x y z u w : X) : (L (K x (K y z)) u w) = (K (L (K x y) u w) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e2438 y x u w))) (e5090 y x u w z)))
theorem e5092 [Identities X] (x y z u w v5 : X) : (K (L (K x y) (z*(K y u)) w) v5) = (L (K x (K y v5)) z w) :=
  (Eq.symm (Eq.trans (e5091 x y v5 z w) (congrArg (fun j : X => (K j v5)) (Eq.symm (e3057 x y z u w)))))
theorem e5093 [Identities X] (x y z u w v5 : X) : (K (L (K x y) (z*(K y u)) w) v5) = (K x (K v5 (L y z w))) :=
  (Eq.trans (e5092 x y z u w v5) (e4871 x y v5 z w))
theorem e5094 [Identities X] (x y z u w v5 : X) : (K (L (K x y) (z*(K y u)) w) v5) = (K (b (L (K y x) z w) (1:X)) v5) :=
  (Eq.symm (Eq.trans (e5090 y x z w v5) (Eq.symm (e5092 x y z u w v5))))
theorem e5095 [Identities X] (x y z u w v5 : X) : (K (L (K x (b y (1:X))) (z*(K (b y (1:X)) u)) w) v5) = (K (b (K (b (L y z w) (1:X)) x) (1:X)) v5) :=
  (Eq.trans (e5094 x (b y (1:X)) z u w v5) (congrArg (fun j : X => (K (b j (1:X)) v5)) (e2383 y x z w)))
theorem e5096 [Identities X] (x y z u w : X) : (K (b (K (b (L x y z) (1:X)) u) (1:X)) w) = (K u (K w (L (b x (1:X)) y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5093 u (b x (1:X)) y (1:X) z w)) (e5095 u x y (1:X) z w)))
theorem e5097 [Identities X] (x y z u w : X) : (K x (K y (L z u w))) = (K z (K x (L y u w))) :=
  (Eq.trans (Eq.symm (e4876 x z y u w)) (e2620 x z (L y u w)))
theorem e5098 [Identities X] (x y z : X) : (K x (K (b y (1:X)) z)) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3354 x y z))) (e3184 x z y))
theorem e5099 [Identities X] (x y z u w : X) : (K x (K y (L (b z (1:X)) u w))) = (K y (K z (L x u w))) :=
  (Eq.trans (Eq.symm (e5097 y (b z (1:X)) x u w)) (e5098 y z (L x u w)))
theorem e5100 [Identities X] (x y z u w : X) : (K (b (K (b (L x y z) (1:X)) u) (1:X)) w) = (K w (K x (L u y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e5096 x y z u w))) (e5099 u w x y z))
theorem e5101 [Identities X] (x y z u : X) : (K x (K (s y (b z (1:X))) (L u (b z (1:X)) z))) = (K (b (K (b (T (z*y) z) (1:X)) u) (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) x)) (e5088 y z u))) (e5100 (s y (b z (1:X))) (b z (1:X)) z u x)))
theorem e5102 [Identities X] (x y z u : X) : (K x (K (s y (b z (1:X))) (L u (b z (1:X)) z))) = (K (K u (b (T (z*y) z) (1:X))) x) :=
  (Eq.trans (e5101 x y z u) (congrArg (fun j : X => (K j x)) (e2399 (b (T (z*y) z) (1:X)) u)))
theorem e5103 [Identities X] (x y z u : X) : (K x (K (s y (b z (1:X))) (L u (b z (1:X)) z))) = (K u (K (b (T (z*y) z) (1:X)) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5102 x y z u))) (e2589 u (b (T (z*y) z) (1:X)) x))
theorem e5104 [Identities X] (x y z u : X) : (K x (K (s y (b z (1:X))) (L u (b z (1:X)) z))) = (K u (K x (T (z*y) z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e5103 x y z u))) (e3354 u (T (z*y) z) x))
theorem e5105 [Identities X] (x y z u : X) : (K x (K (y*z) (L u (b z (1:X)) z))) = (K u (K x (T (z*y) z))) :=
  (Eq.trans (Eq.symm (e5080 x y z (L u (b z (1:X)) z))) (e5104 x y z u))
theorem e5106 [Identities X] (x y z u : X) : (K x (K y (T (z*(s u z)) z))) = (K y (K u (L x (b z (1:X)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K y (K j (L x (b z (1:X)) z)))) (e17 u z))) (e5105 y (s u z) z x)))
theorem e5107 [Identities X] (x y z u : X) : (K x (K y (T (z*(s u z)) z))) = (K x (K u (L y (b z (1:X)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5106 y x z u)) (e2620 y x (T (z*(s u z)) z))))
theorem e5108 [Identities X] (x y z u : X) : (K x (K y (b (b (s z u) (1:X)) u))) = (K x (K z (L y (b u (1:X)) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5107 x y u z)) (e4863 x y u (s z u))))
theorem e5109 [Identities X] (x y z u : X) : (b (s x y) (T x (K z u))) = (y*(K z (K u (b (b (s x y) (1:X)) y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) (T j (K z u)))) (e17 x y))) (e4865 (s x y) y z u))
theorem e5110 [Identities X] (x y z u : X) : (b (s x y) (T x (K z u))) = (y*(K z (K x (L u (b y (1:X)) y)))) :=
  (Eq.trans (e5109 x y z u) (congrArg (fun j : X => (y*j)) (e5108 z u x y)))
theorem e5111 [Identities X] (x y z u : X) : (b (s x y) (T x (K z u))) = (y*(K x (K z (L u (b y (1:X)) y)))) :=
  (Eq.trans (e5110 x y z u) (congrArg (fun j : X => (y*j)) (e2620 z x (L u (b y (1:X)) y))))
theorem e5112 [Identities X] (x y z u : X) : (b (s x y) (T x (K z u))) = (y*(K x (K z u))) :=
  (Eq.trans (e5111 x y z u) (congrArg (fun j : X => (y*j)) (e5078 x z u y)))
theorem e5113 [Identities X] (x y z u : X) : (b (s x y) (T x (K z u))) = (y*(K z (K u x))) :=
  (Eq.trans (e5112 x y z u) (congrArg (fun j : X => (y*j)) (Eq.symm (e2590 z u x))))
theorem e5114 [Identities X] (x y z u : X) : ((x*(T y (K z u)))*(K u (K (L z y x) (x*((K z u)*y))))) = ((T (x*((K z u)*y)) (L (K u z) y x))*(L (K u z) y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4913 x z u y)) (e5113 (x*((K z u)*y)) (x*(T y (K z u))) u (L z y x))))
theorem e5115 [Identities X] (x y z u : X) : ((T (x*((K y z)*u)) (L (K z y) u x))*(L (K z y) u x)) = ((x*(T u (K y z)))*(K z (K (L y u x) (x*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(T u (K y z)))*(K z j))) (e3377 y u x x z u))) (e5114 x u y z)))
theorem e5116 [Identities X] (x y z u : X) : ((T (x*((K y z)*u)) (L (K z y) u x))*(L (K z y) u x)) = ((x*(T u (K y z)))*(K z (K (x*u) (L y u x)))) :=
  (Eq.trans (e5115 x y z u) (congrArg (fun j : X => ((x*(T u (K y z)))*j)) (e3184 z (L y u x) (x*u))))
theorem e5117 [Identities X] (x y z u : X) : ((T (x*((K y z)*u)) (L (K z y) u x))*(L (K z y) u x)) = ((x*(T u (K y z)))*(K z (K y (x*u)))) :=
  (Eq.trans (e5116 x y z u) (congrArg (fun j : X => ((x*(T u (K y z)))*j)) (e4898 z x u y)))
theorem e5118 [Identities X] (x y z u : X) : ((T (x*((K y z)*u)) (L (K z y) u x))*(L (K z y) u x)) = ((x*(T u (K y z)))*(K y (K z (x*u)))) :=
  (Eq.trans (e5117 x y z u) (congrArg (fun j : X => ((x*(T u (K y z)))*j)) (e2620 z y (x*u))))
theorem e5119 [Identities X] (x y z u : X) : ((T (x*((K y z)*u)) (K z (L y u x)))*(L (K z y) u x)) = ((x*(T u (K y z)))*(K y (K z (x*u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (x*((K y z)*u)) j)*(L (K z y) u x))) (e3793 z y u x))) (e5118 x y z u))
theorem e5120 [Identities X] (x y z u : X) : (T ((b x y)*x) z) = (u*x) → (b x (T y z)) = u :=
  fun h1 => (e18 (b x (T y z)) x u (Eq.trans (Eq.symm (e2044 x y z)) h1))
theorem e5121 [Identities X] (x y z u w v5 : X) : (T (x*(K (b (L (b y (1:X)) z u) (1:X)) w)) (K w v5)) = ((T x (K w v5))*(L (K y w) z u)) :=
  (Eq.trans (e2763 x (b (L (b y (1:X)) z u) (1:X)) w v5) (congrArg (fun j : X => ((T x (K w v5))*j)) (e2384 y z u w)))
theorem e5122 [Identities X] (x y z u w v5 : X) : (T (x*(L (K y z) u w)) (K z v5)) = ((T x (K z v5))*(L (K y z) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) (K z v5))) (e2384 y u w z))) (e5121 x y u w z v5))
theorem e5123 [Identities X] (x y z u w v5 : X) : (b (L (K x y) z u) (T w (K y v5))) = (T (b (L (K x y) z u) w) (K y v5)) :=
  (e5120 (L (K x y) z u) w (K y v5) (T (b (L (K x y) z u) w) (K y v5)) (e5122 (b (L (K x y) z u) w) x y z u v5))
theorem e5124 [Identities X] (x y z u w v5 : X) : (b (L (K x y) z u) (T w (K y v5))) = (T ((L (K y x) z u)*w) (K y v5)) :=
  (Eq.trans (e5123 x y z u w v5) (congrArg (fun j : X => (T j (K y v5))) (e3073 x y z u w)))
theorem e5125 [Identities X] (x y z u w v5 : X) : (T ((L (K x y) z u)*w) (K x v5)) = ((L (K x y) z u)*(T w (K x v5))) :=
  (Eq.trans (Eq.symm (e5124 y x z u w v5)) (e3073 y x z u (T w (K x v5))))
theorem e5126 [Identities X] (x y z u w v5 : X) : (T ((L (K x y) z u)*(T w (L (K x y) z u))) (K x v5)) = ((T w (K x v5))*(L (K x y) z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5125 x y z u (T w (L (K x y) z u)) v5))) (e99 (L (K x y) z u) w (K x v5)))
theorem e5127 [Identities X] (x y z u w v5 : X) : (T (x*(L (K y z) u w)) (K y v5)) = ((T x (K y v5))*(L (K y z) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K y v5))) (e23 (L (K y z) u w) x))) (e5126 y z u w x v5))
theorem e5128 [Identities X] (x y z u : X) : (T ((x*((K y z)*u))*(L (K z y) u x)) (K z (L y u x))) = ((x*(T u (K y z)))*(K y (K z (x*u)))) :=
  (Eq.trans (e5127 (x*((K y z)*u)) z y u x (L y u x)) (e5119 x y z u))
theorem e5129 [Identities X] (x y z u : X) : ((x*(T y (K z u)))*(K z (K u (x*y)))) = (T (x*(T y (K z u))) (K u (L z y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K u (L z y x)))) (e2783 x z u y))) (e5128 x z u y)))
theorem e5130 (x y z u : X) : ((x*y)*((K y x)*z)) = ((y*x)*u) → (L z (K y x) (x*y)) = u :=
  fun h1 => (e230 (x*y) (K y x) u z (Eq.trans (congrArg (fun j : X => (j*u)) (e6 x y)) (Eq.symm h1)))
theorem e5131 [Identities X] (x y z : X) : (L x (K y z) (z*y)) = x :=
  (e5130 z y x x (e4058 z y x))
theorem e5132 [Identities X] (x y z : X) : (L x (K (b y z) y) z) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (K (b y z) y) j)) (e3 y z))) (e5131 x (b y z) y))
theorem e5133 [Identities X] (x y z : X) : (L x (K y (b y z)) z) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j z)) (e3902 y z))) (e5132 x (b y z) z))
theorem e5134 [Identities X] (x y z : X) : (b (x*(s y x)) (y*z)) = ((K (b x y) x)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (e5133 ((K (b x y) x)*z) x y)) (e3922 x y z)))
theorem e5135 [Identities X] (x y z : X) : ((K (b x y) x)*(b y z)) = (b (x*(s y x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(s y x)) j)) (e3 y z))) (e5134 x y (b y z))))
theorem e5136 [Identities X] (x y z : X) : (((b x y)*x)*(b y z)) = (y*(b (x*(s y x)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e5135 x y z))) (e4059 y x (b y z))))
theorem e5137 [Identities X] (x y z : X) : (x*(b (y*(s x y)) z)) = ((K (b y x) y)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (e4129 y x z)) (e5136 y x z)))
theorem e5138 [Identities X] (x y z : X) : (b (x*(s y x)) ((K x (b x y))*(y*z))) = z :=
  (e2 y z ((K (b x y) x)*((K x (b x y))*(y*z))) (b (x*(s y x)) ((K x (b x y))*(y*z))) (Eq.symm (e2615 (b x y) x (y*z))) (e5137 y x ((K x (b x y))*(y*z))))
theorem e5139 [Identities X] (x y z : X) : (b (x*(s y x)) ((K x (b x y))*(y*z))) = (L z y (K x (b x y))) :=
  (Eq.symm (Eq.trans (e30 z y (K x (b x y))) (congrArg (fun j : X => (b j ((K x (b x y))*(y*z)))) (e4195 x y))))
theorem e5140 [Identities X] (x y z : X) : (L x y (K z (b z y))) = x :=
  (Eq.symm (Eq.trans (Eq.symm (e5138 z y x)) (e5139 z y x)))
theorem e5141 [Identities X] (x y z : X) : (L x (y*z) (K z y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (y*z) j)) (e4395 z y))) (e5140 x (y*z) (b (b z (1:X)) (1:X))))
theorem e5142 [Identities X] (x y z u : X) : (b (x*((K y x)*z)) ((K y x)*(x*(z*u)))) = (L (L u z x) (x*z) (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K y x)*(x*(z*u))))) (e3474 y x z))) (e1800 (K y x) x z u))
theorem e5143 [Identities X] (x y z u : X) : (b (x*((K y x)*z)) (x*((K y x)*(z*u)))) = (L (L u z x) (x*z) (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*((K y x)*z)) j)) (e3474 y x (z*u)))) (e5142 x y z u))
theorem e5144 [Identities X] (x y z : X) : ((x*(K y x))*z) = (x*((K y x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e2350 y x))) (e4572 y x z))
theorem e5145 [Identities X] (x y z u : X) : (b (x*((K y x)*z)) ((x*(K y x))*(z*u))) = (L u z (x*(K y x))) :=
  (Eq.symm (Eq.trans (e30 u z (x*(K y x))) (congrArg (fun j : X => (b j ((x*(K y x))*(z*u)))) (e5144 x y z))))
theorem e5146 [Identities X] (x y z u : X) : (b (x*((K y x)*z)) (x*((K y x)*(z*u)))) = (L u z (x*(K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*((K y x)*z)) j)) (e5144 x y (z*u)))) (e5145 x y z u))
theorem e5147 [Identities X] (x y z u : X) : (L (L x y z) (z*y) (K u z)) = (L x y (z*(K u z))) :=
  (Eq.trans (Eq.symm (e5143 z u y x)) (e5146 z u y x))
theorem e5148 [Identities X] (x y z : X) : (L x y (z*(K y z))) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e5141 (L x y z) z y)) (e5147 x y z y)))
theorem e5149 [Identities X] (x y z : X) : (L x y (T z y)) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e2800 z y))) (e5148 x y (T z y))))
theorem e5150 [Identities X] (x y z u w : X) : (L (K x y) ((K z x)*u) w) = (K (L x (b (T x z) u) w) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x y) j w)) (e2523 x z u))) (e2657 x y (b (T x z) u) w))
theorem e5151 [Identities X] (x y z u w : X) : (L (K x y) ((K z x)*u) w) = (L (K x y) u w) :=
  (Eq.trans (e5150 x y z u w) (e2660 x z u w y))
theorem e5152 [Identities X] (x y z u w : X) : (L (K x y) ((K x z)*u) w) = (L (K x y) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x y) j w)) (e2615 z x u))) (e5151 x y z ((K x z)*u) w)))
theorem e5153 [Identities X] (x y z u w : X) : (L (K x y) z (T u ((K x w)*z))) = (L (K x y) ((K x w)*z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e5149 (K x y) ((K x w)*z) u)) (e5152 x y w z (T u ((K x w)*z)))))
theorem e5154 [Identities X] (x y z u w : X) : (L (K x y) z (T u ((K x w)*z))) = (L (K x y) z u) :=
  (Eq.trans (Eq.symm (Eq.symm (e5153 x y z u w))) (e5152 x y w z u))
theorem e5155 [Identities X] (x y z : X) : (K (x*y) (T z y)) = (K (y*x) z) :=
  (Eq.symm (e16 (K (x*y) (T z y)) y (y*(K (x*y) z)) (K (y*x) z) (e2595 (x*y) z y) (e4745 y x z)))
theorem e5156 [Identities X] (x y z : X) : (K (x*(s y x)) z) = (K y (T z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T z x))) (e17 y x))) (e5155 (s y x) x z)))
theorem e5157 [Identities X] (x y z : X) : (K ((T x y)*y) z) = (K (x*y) (T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (Eq.symm (e1650 x y)))) (e5156 x (x*y) z))
theorem e5158 [Identities X] (x y z : X) : (K ((b x y)*x) z) = (K y (T z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T z x))) (e3 x y))) (e4746 x (b x y) z)))
theorem e5159 [Identities X] (x y z : X) : (K ((b x y)*x) (T y z)) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e5158 x y (T y z)))) (e509 y z x))
theorem e5160 [Identities X] (x y : X) : (K ((T (b x y) x)*x) y) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e5157 (b x y) x y))) (e5159 x y (b x y)))
theorem e5161 [Identities X] (x y z : X) : (x*(K ((T (b y z) y)*y) z)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e5160 y z)))) (e11 x))
theorem e5162 [Identities X] (x y : X) : (b (T x y) (b (b x (1:X)) (1:X))) = (x*(s (1:X) (T x y))) :=
  (e16 (x*(s (1:X) (T x y))) (K (b x (1:X)) x) (b (T x y) x) (b (T x y) (b (b x (1:X)) (1:X))) (e4441 x y) (e2187 (T x y) x))
theorem e5163 [Identities X] (x y z : X) : (b (T (s x y) z) (T (s x y) y)) = ((b y x)*(b (T (s x y) z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (T (s x y) z) (1:X)))) (e43 x y))) (e471 (s x y) y z)))
theorem e5164 [Identities X] (x y z : X) : ((b x y)*(b (T (s y x) z) (1:X))) = (b (T (s y x) z) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (s y x) z) j)) (e43 y x))) (e5163 y x z)))
theorem e5165 [Identities X] (x y z : X) : (b (T (s x (b y x)) z) (b (b y x) x)) = ((b (b y x) x)*(b (T y z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b y x) x)*(b (T j z) (1:X)))) (e165 x y))) (e5164 (b y x) x z)))
theorem e5166 [Identities X] (x y z : X) : ((b (b x y) y)*(b (T x z) (1:X))) = (b (T x z) (b (b x y) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j z) (b (b x y) y))) (e165 y x))) (e5165 y x z)))
theorem e5167 [Identities X] (x y : X) : ((x*(K y x))*(b (b y (1:X)) (1:X))) = ((b (b y (1:X)) (1:X))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b y (1:X)) (1:X))*j)) (e2592 x y))) (e1480 y (x*(K y x)))))
theorem e5168 [Identities X] (x y z : X) : (R (s ((K x (b x (1:X)))*y) z) z (K (b x (1:X)) x)) = (s y (z*(K (b x (1:X)) x))) :=
  (Eq.trans (e49 ((K x (b x (1:X)))*y) z (K (b x (1:X)) x)) (congrArg (fun j : X => (s j (z*(K (b x (1:X)) x)))) (e2173 x y)))
theorem e5169 [Identities X] (x y z : X) : (R (s (x*(K y (b y (1:X)))) z) z (K (b y (1:X)) y)) = (s x (z*(K (b y (1:X)) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s j z) z (K (b y (1:X)) y))) (e944 y x))) (e5168 y x z))
theorem e5170 [Identities X] (x y z : X) : (s (x*(K y (b y (1:X)))) z) = (s x (z*(K (b y (1:X)) y))) :=
  (Eq.trans (Eq.symm (e2017 (s (x*(K y (b y (1:X)))) z) z y)) (e5169 x y z))
theorem e5171 [Identities X] (x y z : X) : (s (x*(K y (b y (1:X)))) (z*(b (b y (1:X)) (1:X)))) = (s x (z*y)) :=
  (Eq.trans (e5170 x y (z*(b (b y (1:X)) (1:X)))) (congrArg (fun j : X => (s x j)) (e2414 z y)))
theorem e5172 [Identities X] (x y : X) : (s (s (1:X) (s (1:X) x)) (y*x)) = (s x (y*(b (b x (1:X)) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (y*(b (b x (1:X)) (1:X))))) (e838 x))) (e5171 (s (1:X) (s (1:X) x)) x y)))
theorem e5173 [Identities X] (x y : X) : (s x ((y*(K x y))*(b (b x (1:X)) (1:X)))) = (s (s (1:X) (s (1:X) x)) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (1:X) (s (1:X) x)) j)) (e2543 y x))) (e5172 x (y*(K x y)))))
theorem e5174 [Identities X] (x y : X) : (s (s (1:X) (s (1:X) x)) (x*y)) = (s x ((b (b x (1:X)) (1:X))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e5167 y x))) (e5173 x y)))
theorem e5175 [Identities X] (x y : X) : (s (s (1:X) (s (1:X) x)) (x*(b (T x y) (1:X)))) = (s x (b (T x y) (b (b x (1:X)) (1:X)))) :=
  (Eq.trans (e5174 x (b (T x y) (1:X))) (congrArg (fun j : X => (s x j)) (e5166 x (1:X) y)))
theorem e5176 [Identities X] (x y : X) : (s x (b (T x y) (b (b x (1:X)) (1:X)))) = (s (s (1:X) (s (1:X) x)) (K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s (1:X) (s (1:X) x)) j)) (Eq.symm (e2662 y x)))) (e5175 x y)))
theorem e5177 [Identities X] (x y : X) : (K x (s (1:X) (s (1:X) y))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e1544 (1:X) (1:X) y))) (e2432 x (s (1:X) (s (1:X) y)))))
theorem e5178 [Identities X] (x y : X) : (T x y) = (s x (K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e2347 y x)))) (e165 x (T x y))))
theorem e5179 [Identities X] (x y : X) : (s (s (1:X) (s (1:X) x)) (K y x)) = (T (s (1:X) (s (1:X) x)) y) :=
  (Eq.symm (Eq.trans (e5178 (s (1:X) (s (1:X) x)) y) (congrArg (fun j : X => (s (s (1:X) (s (1:X) x)) j)) (e5177 y x))))
theorem e5180 [Identities X] (x y : X) : (s x (b (T x y) (b (b x (1:X)) (1:X)))) = (T (s (1:X) (s (1:X) x)) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e5176 x y))) (e5179 x y))
theorem e5181 [Identities X] (x y : X) : (s x (x*(s (1:X) (T x y)))) = (T (s (1:X) (s (1:X) x)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e5162 x y))) (e5180 x y))
theorem e5182 [Identities X] (x y : X) : (b (T (s (1:X) (s (1:X) x)) y) x) = (x*(s (1:X) (T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e5181 x y))) (e97 x (x*(s (1:X) (T x y)))))
theorem e5183 [Identities X] (x y z : X) : (K x (T (b y z) z)) = (K x (s z y)) :=
  (Eq.trans (e2558 x (b y z) z) (e3342 x y z))
theorem e5184 [Identities X] (x y z : X) : (K x (s y (s y z))) = (K x (T z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j y))) (e97 y z))) (e5183 x (s y z) y)))
theorem e5185 [Identities X] (x y : X) : (K (s x (s x y)) (b y x)) = (K y (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b y x))) (e2245 x y))) (e3901 (s x (s x y)) (b y x))))
theorem e5186 [Identities X] (x y z : X) : (b (T x y) (T x z)) = ((K y x)*(K x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (Eq.symm (e2349 x z)))) (e3473 x y (K x z)))
theorem e5187 [Identities X] (x y z : X) : (b (T x y) (T x z)) = ((K x z)*(K y x)) :=
  (Eq.symm (Eq.trans (e2653 x z y) (Eq.symm (e5186 x y z))))
theorem e5188 [Identities X] (x y z : X) : ((K (s x (s x y)) (b y x))*(K z (s x (s x y)))) = (b (T (s x (s x y)) z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (s x (s x y)) z) j)) (e2245 x y))) (e5187 (s x (s x y)) z (b y x))))
theorem e5189 [Identities X] (x y z : X) : ((K x (b x y))*(K z (s y (s y x)))) = (b (T (s y (s y x)) z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (s y (s y x))))) (e5185 y x))) (e5188 y x z))
theorem e5190 [Identities X] (x y z : X) : ((K x (b x y))*(K z (T x y))) = (b (T (s y (s y x)) z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b x y))*j)) (e5184 z y x))) (e5189 x y z))
theorem e5191 [Identities X] (x y z : X) : (s (x*(K y z)) z) = (s x (T z y)) :=
  (e19 (s x (T z y)) z (x*(K y z)) (e2709 x z y))
theorem e5192 [Identities X] (x y : X) : (K (x*(K y x)) y) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e2592 x y))) (e3901 (x*(K y x)) y)))
theorem e5193 [Identities X] (x y : X) : (b (K x y) x) = (x*(K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2399 x y))) (e1272 x y)))
theorem e5194 [Identities X] (x y z : X) : (L (x*(K y x)) (K x y) z) = (b (z*(K x y)) (z*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (K x y) z)) (e5193 x y))) (e209 (K x y) x z))
theorem e5195 [Identities X] (x y z : X) : (L (x*(K y x)) (K (x*(K y x)) y) z) = (b (z*(K x y)) (z*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*(K y x)) j z)) (Eq.symm (e5192 x y)))) (e5194 x y z))
theorem e5196 [Identities X] (x y z : X) : (b (x*(K y z)) (x*y)) = (y*(K z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e2648 (y*(K z y)) z x)) (e5195 y z x)))
theorem e5197 [Identities X] (x y z : X) : (s x (y*(K z y))) = ((s x y)*(K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e5196 (s x y) y z))) (e712 x ((s x y)*(K y z)) y))
theorem e5198 [Identities X] (x y z : X) : (s x (s (y*z) y)) = ((s x z)*(K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e2350 y z)))) (e5197 x z y))
theorem e5199 [Identities X] (x y z : X) : (s (x*y) (s (z*y) z)) = (x*(K y z)) :=
  (Eq.trans (e5198 (x*y) z y) (congrArg (fun j : X => (j*(K y z))) (e15 x y)))
theorem e5200 [Identities X] (x y z : X) : ((s x (y*(K z y)))*y) = (x*(K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5199 x y z)) (e2352 x y z)))
theorem e5201 [Identities X] (x y z : X) : ((s x (s y (s y z)))*z) = (x*(K z (b z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x j)*z)) (Eq.symm (e2236 y z)))) (e5200 x z (b z y)))
theorem e5202 [Identities X] (x y z u : X) : ((x*(K y (s z (s z u))))*(K u (b u z))) = ((s x (T (s z (s z u)) y))*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e5191 x y (s z (s z u))))) (e5201 (x*(K y (s z (s z u)))) z u)))
theorem e5203 [Identities X] (x y z u : X) : ((x*(K y (T z u)))*(K z (b z u))) = ((s x (T (s u (s u z)) y))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(K z (b z u)))) (e5184 y u z))) (e5202 x y u z))
theorem e5204 [Identities X] (x y z u w : X) : ((x*(K (T y z) u))*(K u w)) = ((x*(K u w))*(K y (T u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K u w))*j)) (e2562 y z u))) (e3028 x u w (T y z))))
theorem e5205 [Identities X] (x y z u w : X) : ((x*(K y (T z u)))*(K z w)) = ((x*(K z w))*(K y (T z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(K z w))) (e2562 y u z))) (e5204 x y u z w))
theorem e5206 [Identities X] (x y z u w : X) : (L (K x (T y z)) (K y u) w) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x (T y z)) j w)) (e2600 y z u))) (e4610 x (T y z) (T u z) w))
theorem e5207 [Identities X] (x y z u w : X) : ((x*(K y z))*(K u (T y w))) = (x*((K y z)*(K u (T y w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*j)) (e5206 u y w z x))) (e37 x (K y z) (K u (T y w))))
theorem e5208 [Identities X] (x y z u w : X) : ((x*(K y (T z u)))*(K z w)) = (x*((K z w)*(K y (T z u)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e5205 x y z u w))) (e5207 x z w y u))
theorem e5209 [Identities X] (x y z u : X) : (x*((K y (b y z))*(K u (T y z)))) = ((s x (T (s z (s z y)) u))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (e5203 x u y z)) (e5208 x u y z (b y z))))
theorem e5210 [Identities X] (x y z u : X) : ((s x (T (s y (s y z)) u))*z) = (x*(b (T (s y (s y z)) u) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e5190 z y u))) (e5209 x z y u)))
theorem e5211 [Identities X] (x y z : X) : ((s x (T (s (1:X) (s (1:X) y)) z))*y) = (x*(y*(s (1:X) (T y z)))) :=
  (Eq.trans (e5210 x (1:X) y z) (congrArg (fun j : X => (x*j)) (e5182 y z)))
theorem e5212 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(s y (b x (1:X)))) = (s y (s (1:X) x)) :=
  (Eq.trans (e579 x (s y (b x (1:X)))) (e723 y x))
theorem e5213 [Identities X] (x y : X) : ((K x (b x (1:X)))*(s y (s (1:X) x))) = (s y (b x (1:X))) :=
  (e2 (K (b x (1:X)) x) (s y (b x (1:X))) (s y (s (1:X) x)) ((K x (b x (1:X)))*(s y (s (1:X) x))) (e5212 x y) (e1585 x (s y (s (1:X) x))))
theorem e5214 [Identities X] (x y z : X) : ((K (s (1:X) (T x y)) (b (s (1:X) (T x y)) (1:X)))*(s z (T (s (1:X) (s (1:X) x)) y))) = (s z (b (s (1:X) (T x y)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (s (1:X) (T x y)) (b (s (1:X) (T x y)) (1:X)))*(s z j))) (e1124 x y))) (e5213 (s (1:X) (T x y)) z))
theorem e5215 [Identities X] (x y z : X) : ((K (b (T x y) (1:X)) (T x y))*(s z (T (s (1:X) (s (1:X) x)) y))) = (s z (b (s (1:X) (T x y)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s z (T (s (1:X) (s (1:X) x)) y)))) (e149 (T x y)))) (e5214 x y z))
theorem e5216 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(s y (T (s (1:X) (s (1:X) x)) z))) = (s y (b (s (1:X) (T x z)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s y (T (s (1:X) (s (1:X) x)) z)))) (e1121 x z))) (e5215 x z y))
theorem e5217 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(s y (T (s (1:X) (s (1:X) x)) z))) = (s y (T x z)) :=
  (Eq.trans (e5216 x y z) (congrArg (fun j : X => (s y j)) (e97 (1:X) (T x z))))
theorem e5218 [Identities X] (x y z : X) : ((b (b x (1:X)) (1:X))*(s y (T x z))) = (x*(s y (T (s (1:X) (s (1:X) x)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b x (1:X)) (1:X))*j)) (e5217 x y z))) (e1826 x (s y (T (s (1:X) (s (1:X) x)) z))))
theorem e5219 [Identities X] (x y z : X) : (((K x y)*z)*(K y (K x z))) = (z*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*z)*j)) (e2585 z x y))) (e6 (K x y) z))
theorem e5220 [Identities X] (x y z u w : X) : (R (K x y) ((T y (T z u))*u) w) = (K x (R y (u*(K y z)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x y) j w)) (Eq.symm (e2642 y z u)))) (e3472 x y (u*(K y z)) w))
theorem e5221 [Identities X] (x y z u w : X) : (R (K x y) ((T y z)*u) w) = (K (T x z) (R (T y z) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j ((T y z)*u) w)) (e2600 x z y))) (e3472 (T x z) (T y z) u w))
theorem e5222 [Identities X] (x y z u w : X) : (K (T x y) (R (T z y) u w)) = (K x (R z u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x y) j)) (Eq.symm (e55 z y u w)))) (e2600 x y (R z u w)))
theorem e5223 [Identities X] (x y z u w : X) : (R (K x y) ((T y z)*u) w) = (K x (R y u w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5221 x y z u w))) (e5222 x z y u w))
theorem e5224 [Identities X] (x y z u w : X) : (K x (R y (z*(K y u)) w)) = (K x (R y z w)) :=
  (Eq.trans (Eq.symm (e5220 x y u z w)) (e5223 x y (T u z) z w))
theorem e5225 [Identities X] (x y z u w : X) : (K x (R y ((K y z)*u) w)) = (K x (R y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (R y j w))) (e2557 u y z))) (e5224 x y u (T z u) w))
theorem e5226 [Identities X] (x y z u w v5 : X) : (K (R x ((K x y)*z) u) w) = (b (v5*(K w (R x z u))) v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (v5*j) v5)) (e5225 w x y z u))) (e2475 v5 w (R x ((K x y)*z) u))))
theorem e5227 [Identities X] (x y z u w : X) : (K (R x ((K x y)*z) u) w) = (K (R x z u) w) :=
  (Eq.trans (Eq.symm (Eq.symm (e5226 x y z u w (R x z u)))) (e2386 (R x z u) w))
theorem e5228 [Identities X] (x y z : X) : (b x ((K x y)*z)) = ((K x y)*(b x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e2768 x y z))) (e2704 x y (b x z)))
theorem e5229 [Identities X] (x y z u w : X) : (K (R x ((K x y)*(b x z)) u) w) = (R (K x w) ((K x y)*z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R x j u) w)) (e5228 x y z))) (e3990 x ((K x y)*z) u w))
theorem e5230 [Identities X] (x y z u w : X) : (R (K x y) ((K x z)*u) w) = (K (R x (b x u) w) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e5227 x z (b x u) w y)) (e5229 x z u w y)))
theorem e5231 [Identities X] (x y z u w : X) : (R (K x y) ((K x z)*u) w) = (R (K x y) u w) :=
  (Eq.trans (Eq.symm (Eq.symm (e5230 x y z u w))) (e3990 x u w y))
theorem e5232 [Identities X] (x y z u w v5 : X) : (R (K x y) (z*((K u x)*w)) v5) = (R (K x y) (z*w) v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x y) j v5)) (e3942 x z w u))) (e5231 x y (s (z*w) (z*(b u w))) (z*((K u x)*w)) v5)))
theorem e5233 [Identities X] (x y z u w v5 : X) : (R (K x y) (z*(u*(K w x))) v5) = (R (K x y) (z*u) v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x y) (z*j) v5)) (e2933 w u x))) (e5232 x y z (T w u) u v5))
theorem e5234 [Identities X] (x y z u : X) : (K x (R y (T z y) u)) = (K x (R y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (R y j u))) (e2799 z y))) (e5224 x y (T z y) z u)))
theorem e5235 [Identities X] (x y z u : X) : (R (K x y) (z*y) u) = (K x (R y (T z y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (R y j u))) (Eq.symm (e13 z y)))) (e3458 x y (z*y) u)))
theorem e5236 [Identities X] (x y z u : X) : (R (K x y) (z*y) u) = (K x (R y z u)) :=
  (Eq.trans (e5235 x y z u) (e5234 x y z u))
theorem e5237 [Identities X] (x y z u w : X) : (R (K x y) (z*(y*(K u x))) w) = (K x (R (y*(K u x)) z w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (z*(y*(K u x))) w)) (e2745 x y u))) (e5236 x (y*(K u x)) z w))
theorem e5238 [Identities X] (x y z u w : X) : (R (K x y) (z*y) u) = (K x (R (y*(K w x)) z u)) :=
  (Eq.trans (Eq.symm (e5233 x y z y w u)) (e5237 x y z w u))
theorem e5239 [Identities X] (x y z u w : X) : (K x (R (y*(K z x)) u w)) = (K x (R y u w)) :=
  (Eq.trans (Eq.symm (e5238 x y u w z)) (e5236 x y u w))
theorem e5240 [Identities X] (x y z u w : X) : (K x (R (y*(K x z)) u w)) = (K x (R y u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (R j u w))) (e2474 y x z))) (e5239 x (y*(K x z)) z u w)))
theorem e5241 [Identities X] (x y z u w : X) : (K x (R ((K y x)*z) u w)) = (K x (R (z*(K y x)) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (R j u w))) (e5219 y x z))) (e5240 x ((K y x)*z) (K y z) u w)))
theorem e5242 [Identities X] (x y z u w : X) : (K x (s y (((K z x)*u)*w))) = (K x (s y (u*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y (j*w)))) (e2884 u z x))) (e4431 x y u (s u (s u z)) w))
theorem e5243 [Identities X] (x y z u w : X) : (K x (R (R y (K z x) u) ((K z x)*u) w)) = (K x (s (((y*(K z x))*u)*w) (u*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4263 y (K z x) u w))) (e5242 x (((y*(K z x))*u)*w) z u w))
theorem e5244 [Identities X] (x y z u : X) : (R (K x y) (T y z) u) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e1934 y z u))) (e3457 x (T y z) u y)))
theorem e5245 [Identities X] (x y z : X) : (R (K x y) y z) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x y) j z)) (e14 y))) (e5244 x y y z))
theorem e5246 [Identities X] (x y z u : X) : (R (K x y) (y*(K z x)) u) = (K x (y*(K z x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (y*(K z x)) u)) (e2745 x y z))) (e5245 x (y*(K z x)) u))
theorem e5247 [Identities X] (x y z u : X) : (K x (R y (K z x) u)) = (K x (y*(K z x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5246 x y z u)) (e3472 x y (K z x) u)))
theorem e5248 [Identities X] (x y z u : X) : (K x (R y (K z x) u)) = (K x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e5247 x y z u))) (e2745 x y z))
theorem e5249 [Identities X] (x y z u w v5 : X) : (K x (R (R y (K z x) u) w v5)) = (K x (R y w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e547 y w v5 (K z x) u))) (e5248 x (R y w v5) z u))
theorem e5250 [Identities X] (x y z u w : X) : (K x (s (((y*(K z x))*u)*w) (u*w))) = (K x (R y ((K z x)*u) w)) :=
  (Eq.trans (Eq.symm (e5243 x y z u w)) (e5249 x y z u ((K z x)*u) w))
theorem e5251 [Identities X] (x y z u w : X) : (K x (R (y*(K z x)) u w)) = (K x (R y ((K z x)*u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e48 (y*(K z x)) u w)))) (e5250 x y z u w))
theorem e5252 [Identities X] (x y z u w : X) : (K x (R ((K y x)*z) u w)) = (K x (R z ((K y x)*u) w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5241 x y z u w))) (e5251 x z y u w))
theorem e5253 [Identities X] (x y z u w : X) : (x*(K x (R y ((K z x)*u) w))) = (T x (R ((K z x)*y) u w)) :=
  (Eq.symm (Eq.trans (e2349 x (R ((K z x)*y) u w)) (congrArg (fun j : X => (x*j)) (e5252 x z y u w))))
theorem e5254 [Identities X] (x y z u w : X) : (T x (R ((K y x)*z) u w)) = (T x (R z ((K y x)*u) w)) :=
  (Eq.symm (Eq.trans (e2349 x (R z ((K y x)*u) w)) (e5253 x z y u w)))
theorem e5255 [Identities X] (x y z u w : X) : (T x (R (b x y) ((K z x)*u) w)) = (T x (R (b (T x z) y) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (R j u w))) (e2842 z x y))) (e5254 x z (b x y) u w)))
theorem e5256 [Identities X] (x y z u w : X) : (R (K x y) (z*(T y u)) w) = (K x (R y (z*(K y u)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x y) j w)) (e2445 z y u))) (e5236 x y (z*(K y u)) w))
theorem e5257 [Identities X] (x y z u w : X) : (R (K x y) (z*(T y u)) w) = (K x (R y z w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5256 x y z u w))) (e5224 x y z u w))
theorem e5258 [Identities X] (x y z u w : X) : (K x (R y (s z (T y u)) w)) = (R (K x y) z w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x y) j w)) (e17 z (T y u)))) (e5257 x y (s z (T y u)) u w)))
theorem e5259 [Identities X] (x y z u w : X) : (R (K x y) (z*(K u y)) w) = (K x (R y (s z (T y u)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x y) j w)) (e2709 z y u))) (e5236 x y (s z (T y u)) w))
theorem e5260 [Identities X] (x y z u w : X) : (R (K x y) (z*(K u y)) w) = (R (K x y) z w) :=
  (Eq.trans (e5259 x y z u w) (e5258 x y z u w))
theorem e5261 [Identities X] (x y z u w : X) : (R (K x y) ((K y z)*u) w) = (R (K x y) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x y) j w)) (e2556 y z u))) (e5260 x y ((K y z)*u) (T z u) w)))
theorem e5262 [Identities X] (x y z u w v5 : X) : (R (K x y) (z*((K u y)*w)) v5) = (R (K x y) (z*w) v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x y) j v5)) (e3942 y z w u))) (e5261 x y (s (z*w) (z*(b u w))) (z*((K u y)*w)) v5)))
theorem e5263 [Identities X] (x y z u w : X) : (K (s x (((K y z)*u)*w)) z) = (K (s x (u*w)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x (j*w)) z)) (e2884 u y z))) (e4955 x u (s u (s u y)) z w))
theorem e5264 [Identities X] (x y z u w : X) : (K (R (R x (K y z) u) ((K y z)*u) w) z) = (K (s (((x*(K y z))*u)*w) (u*w)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e4263 x (K y z) u w))) (e5263 (((x*(K y z))*u)*w) y z u w))
theorem e5265 [Identities X] (x y z u : X) : (R (K x y) (x*(K z y)) u) = (K (x*(K z y)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (x*(K z y)) u)) (e2747 x z y))) (e3170 (x*(K z y)) y u))
theorem e5266 [Identities X] (x y z u : X) : (K (R x (K y z) u) z) = (K (x*(K y z)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e5265 x z y u)) (e3991 x z (K y z) u)))
theorem e5267 [Identities X] (x y z u : X) : (K (R x (K y z) u) z) = (K x z) :=
  (Eq.trans (Eq.symm (Eq.symm (e5266 x y z u))) (e2747 x y z))
theorem e5268 [Identities X] (x y z u w v5 : X) : (K (R (R x (K y z) u) w v5) z) = (K (R x w v5) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e547 x w v5 (K y z) u))) (e5267 (R x w v5) y z u))
theorem e5269 [Identities X] (x y z u w : X) : (K (s (((x*(K y z))*u)*w) (u*w)) z) = (K (R x ((K y z)*u) w) z) :=
  (Eq.trans (Eq.symm (e5264 x y z u w)) (e5268 x y z u ((K y z)*u) w))
theorem e5270 [Identities X] (x y z u w : X) : (K (R (x*(K y z)) u w) z) = (K (R x ((K y z)*u) w) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (Eq.symm (e48 (x*(K y z)) u w)))) (e5269 x y z u w))
theorem e5271 [Identities X] (x y z : X) : (T ((K x y)*z) (K x y)) = (z*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x y))) (e2615 y x z))) (e2545 y x ((K x y)*z))))
theorem e5272 [Identities X] (x y z u w : X) : (K (R (T x (K y z)) u w) z) = (K (R x u w) z) :=
  (Eq.trans (e3980 x (K y z) u w z) (congrArg (fun j : X => (K (R x u w) j)) (e1070 z y)))
theorem e5273 [Identities X] (x y z u w : X) : (K (R ((K x y)*z) u w) y) = (K (R (z*(K x y)) u w) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R j u w) y)) (e5271 x y z))) (e5272 ((K x y)*z) x y u w)))
theorem e5274 [Identities X] (x y z u w : X) : (K (R ((K x y)*z) u w) y) = (K (R z ((K x y)*u) w) y) :=
  (Eq.trans (e5273 x y z u w) (e5270 z x y u w))
theorem e5275 [Identities X] (x y z : X) : (K ((K x y)*z) y) = (K z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e2884 z x y))) (e2747 z (s z (s z x)) y))
theorem e5276 [Identities X] (x y z u w : X) : (R (K x y) (z*((K u y)*x)) w) = (K (R ((K u y)*x) z w) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (z*((K u y)*x)) w)) (e5275 u y x))) (e4421 ((K u y)*x) y z w))
theorem e5277 [Identities X] (x y z u w : X) : (R (K x y) (z*((K u y)*x)) w) = (K (R x ((K u y)*z) w) y) :=
  (Eq.trans (e5276 x y z u w) (e5274 u y x z w))
theorem e5278 [Identities X] (x y z u w : X) : (R (K x y) (z*x) u) = (K (R x ((K w y)*z) u) y) :=
  (Eq.trans (Eq.symm (e5262 x y z w x u)) (e5277 x y z w u))
theorem e5279 [Identities X] (x y z u w : X) : (K (R x ((K y z)*u) w) z) = (K (R x u w) z) :=
  (Eq.trans (Eq.symm (e5278 x z u w y)) (e4421 x z u w))
theorem e5280 [Identities X] (x y z u w : X) : (T x (R y ((K z x)*u) w)) = (s (1:X) (b x (K (R y u w) x))) :=
  (Eq.trans (e2950 x (R y ((K z x)*u) w)) (congrArg (fun j : X => (s (1:X) (b x j))) (e5279 y z x u w)))
theorem e5281 [Identities X] (x y z u w : X) : (T x (R y ((K z x)*u) w)) = (T x (R y u w)) :=
  (Eq.symm (Eq.trans (e2950 x (R y u w)) (Eq.symm (e5280 x y z u w))))
theorem e5282 [Identities X] (x y z u w : X) : (T x (R (b (T x y) z) u w)) = (T x (R (b x z) u w)) :=
  (Eq.trans (Eq.symm (e5255 x z y u w)) (e5281 x (b x z) y u w))
theorem e5283 [Identities X] (x y z u w : X) : (T x (R (s y (T x z)) u w)) = (T x (R (b (T x z) y) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e133 y (T x z) u w))) (e4921 x (R (s y (T x z)) u w) z)))
theorem e5284 [Identities X] (x y z u w : X) : (T x (R (s y (T x z)) u w)) = (T x (R (b x y) u w)) :=
  (Eq.trans (e5283 x y z u w) (e5282 x z y u w))
theorem e5285 [Identities X] (x y : X) : ((K x (b x (1:X)))*(T (b x (1:X)) y)) = (T (s (1:X) x) y) :=
  (Eq.symm (e2 x ((K x (b x (1:X)))*(T (b x (1:X)) y)) ((T x (b x (1:X)))*(T (b x (1:X)) y)) (T (s (1:X) x) y) (e1811 x (T (b x (1:X)) y)) (Eq.symm (e1839 x y))))
theorem e5286 [Identities X] (x y z u : X) : (R ((s x y)*(K z u)) (K u z) y) = (s x ((K u z)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (K u z) y)) (e2795 (s x y) u z))) (e87 x y (K u z)))
theorem e5287 [Identities X] (x y z u : X) : (R x (K y z) (T z u)) = x :=
  (e830 x (K y z) (T z u) x (e2472 x y z u))
theorem e5288 [Identities X] (x y z u : X) : (s x ((K y z)*(T z u))) = ((s x (T z u))*(K z y)) :=
  (Eq.trans (Eq.symm (e5286 x (T z u) z y)) (e5287 ((s x (T z u))*(K z y)) y z u))
theorem e5289 [Identities X] (x y z : X) : ((s x (T (b y (1:X)) z))*(K (b y (1:X)) y)) = (s x (T (s (1:X) y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e5285 y z))) (e5288 x y (b y (1:X)) z)))
theorem e5290 [Identities X] (x y : X) : (b ((K (b x (1:X)) x)*y) (1:X)) = (b y (K x (b x (1:X)))) :=
  (Eq.symm (e150 (K x (b x (1:X))) ((K (b x (1:X)) x)*y) y (b ((K (b x (1:X)) x)*y) (1:X)) (e2193 x y (b ((K (b x (1:X)) x)*y) (1:X)))))
theorem e5291 [Identities X] (x y : X) : (b (x*(K (b y (1:X)) y)) (1:X)) = (b x (K y (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e579 y x))) (e5290 y x))
theorem e5292 [Identities X] (x y z : X) : (b (s x (T (b y (1:X)) z)) (K y (b y (1:X)))) = (b (s x (T (s (1:X) y) z)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e5289 x y z))) (e5291 (s x (T (b y (1:X)) z)) y)))
theorem e5293 [Identities X] (x y z u w : X) : ((K (R x y z) (T u w))*(K (T u (b x w)) (R x y z))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (T u (b x w)) (R x y z)))) (e4409 x y z u w))) (e3385 (R x y z) (T u (b x w))))
theorem e5294 [Identities X] (x y z u w : X) : (K (T x (b y z)) (R y u w)) = (K (T x z) (R y u w)) :=
  (Eq.symm (e3386 (R y u w) (T x z) (K (T x (b y z)) (R y u w)) (e5293 y u w x z)))
theorem e5295 [Identities X] (x y z : X) : (T x (s (y*z) y)) = (x*(K (T x y) z)) :=
  (Eq.trans (e2349 x (s (y*z) y)) (congrArg (fun j : X => (x*j)) (e4957 x y z)))
theorem e5296 [Identities X] (x y z u w : X) : (T x (R (s (y*z) y) u w)) = (x*(K (T x y) (R z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e58 y z u w)))) (e5295 x y (R z u w)))
theorem e5297 [Identities X] (x y z u w : X) : (T x (R (s y (s y z)) u w)) = (x*(K (T x (b z y)) (R z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (R j u w))) (e2255 z y))) (e5296 x (b z y) z u w))
theorem e5298 [Identities X] (x y z u w : X) : (T x (R (s y (s y z)) u w)) = (x*(K (T x y) (R z u w))) :=
  (Eq.trans (e5297 x y z u w) (congrArg (fun j : X => (x*j)) (e5294 x z y u w)))
theorem e5299 [Identities X] (x y z u w : X) : (T x (R (s (y*z) y) u w)) = (T x (R (s y (s y z)) u w)) :=
  (Eq.trans (e5296 x y z u w) (Eq.symm (e5298 x y z u w)))
theorem e5300 [Identities X] (x y z u w : X) : (T x (R (s (y*z) y) u w)) = (T x (T (R z u w) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e58 y z u w)))) (e4929 x y (R z u w)))
theorem e5301 [Identities X] (x y z u w : X) : (T x (R (s (y*z) y) u w)) = (T x (R (T z y) u w)) :=
  (Eq.trans (e5300 x y z u w) (congrArg (fun j : X => (T x j)) (Eq.symm (e55 z y u w))))
theorem e5302 [Identities X] (x y z u w : X) : (T x (R (s y (s y z)) u w)) = (T x (R (T z y) u w)) :=
  (Eq.trans (Eq.symm (e5299 x y z u w)) (e5301 x y z u w))
theorem e5303 [Identities X] (x y z u w : X) : (T x (R (T y (b y z)) u w)) = (T x (R (s z (s z y)) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (R j u w))) (e2255 y z))) (e5301 x (b y z) y u w)))
theorem e5304 [Identities X] (x y z u w : X) : (T x (R (T y (b y z)) u w)) = (T x (R (T y z) u w)) :=
  (Eq.trans (e5303 x y z u w) (e5302 x z y u w))
theorem e5305 [Identities X] (x y z u w : X) : (T x (R (b (b y z) z) u w)) = (T x (R (T y z) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (R j u w))) (e145 y z))) (e5304 x y z u w))
theorem e5306 [Identities X] (x y z u w v5 : X) : (T x (R (b (b (s y (T (s (1:X) z) u)) (1:X)) (K z (b z (1:X)))) w v5)) = (T x (R (T (s y (T (b z (1:X)) u)) (K z (b z (1:X)))) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (R (b j (K z (b z (1:X)))) w v5))) (e5292 y z u))) (e5305 x (s y (T (b z (1:X)) u)) (K z (b z (1:X))) w v5))
theorem e5307 [Identities X] (x y : X) : (s (1:X) (x*(K (b y (1:X)) y))) = (s (K y (b y (1:X))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e8 (K y (b y (1:X)))))) (e5170 (1:X) y x)))
theorem e5308 [Identities X] (x y z u : X) : (T x (R (s (1:X) y) z u)) = (T x (R (b y (1:X)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e1543 y z u))) (e1478 x (R (b y (1:X)) z u)))
theorem e5309 [Identities X] (x y z u w : X) : (T x (R (b (y*(K (b z (1:X)) z)) (1:X)) u w)) = (T x (R (s (K z (b z (1:X))) y) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (R j u w))) (e5307 y z))) (e5308 x (y*(K (b z (1:X)) z)) u w)))
theorem e5310 [Identities X] (x y z u w : X) : (T x (R (s (K y (b y (1:X))) z) u w)) = (T x (R (b z (K y (b y (1:X)))) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (R j u w))) (e5291 z y))) (e5309 x z y u w)))
theorem e5311 [Identities X] (x y : X) : ((K x (b x (1:X)))*(s (1:X) y)) = (s (K x (b x (1:X))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K x (b x (1:X))) j)) (e1571 y (s (1:X) y) x))) (e1665 (K x (b x (1:X))) y)))
theorem e5312 [Identities X] (x y z u : X) : ((K x (b x (1:X)))*(R ((K (b x (1:X)) x)*y) z u)) = (R y z u) :=
  (e1953 x (R y z u) (R ((K (b x (1:X)) x)*y) z u) (Eq.symm (e1580 x y z u)))
theorem e5313 [Identities X] (x y z u : X) : (R ((K x (b x (1:X)))*y) z u) = ((K x (b x (1:X)))*(R y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b x (1:X)))*(R j z u))) (e1585 x y))) (e5312 x ((K x (b x (1:X)))*y) z u)))
theorem e5314 [Identities X] (x y z u : X) : (R ((K x (b x (1:X)))*y) z u) = ((R y z u)*(K x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e5313 x y z u))) (e944 x (R y z u)))
theorem e5315 [Identities X] (x y z u w : X) : (T x ((R (s (1:X) y) z u)*(K w (b w (1:X))))) = (T x (R (b y (1:X)) z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2025 x (R (s (1:X) y) z u) w))) (e5308 x y z u))
theorem e5316 [Identities X] (x y z u w : X) : (T x (R ((K y (b y (1:X)))*(s (1:X) z)) u w)) = (T x (R (b z (1:X)) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e5314 y (s (1:X) z) u w)))) (e5315 x z u w y))
theorem e5317 [Identities X] (x y z u w : X) : (T x (R (s (K y (b y (1:X))) z) u w)) = (T x (R (b z (1:X)) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (R j u w))) (e5311 y z))) (e5316 x y z u w))
theorem e5318 [Identities X] (x y z u w : X) : (T x (R (b y (K z (b z (1:X)))) u w)) = (T x (R (b y (1:X)) u w)) :=
  (Eq.trans (Eq.symm (e5310 x z y u w)) (e5317 x z y u w))
theorem e5319 [Identities X] (x y z u w v5 : X) : (T x (R (T (s y (T (b z (1:X)) u)) (K z (b z (1:X)))) w v5)) = (T x (R (b (b (s y (T (s (1:X) z) u)) (1:X)) (1:X)) w v5)) :=
  (Eq.trans (Eq.symm (e5306 x y z u w v5)) (e5318 x (b (s y (T (s (1:X) z) u)) (1:X)) z w v5))
theorem e5320 [Identities X] (x y z u : X) : (T x (R (b (b y (1:X)) (1:X)) z u)) = (T x (R y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e1552 y z u)))) (e1479 x (R y z u)))
theorem e5321 [Identities X] (x y z u w v5 : X) : (T x (R (T (s y (T (b z (1:X)) u)) (K z (b z (1:X)))) w v5)) = (T x (R (s y (T (s (1:X) z) u)) w v5)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5319 x y z u w v5))) (e5320 x (s y (T (s (1:X) z) u)) w v5))
theorem e5322 [Identities X] (x y z u w v5 : X) : (T x (R (s y (T (s (1:X) z) u)) w v5)) = (T x (R (s y (T (b z (1:X)) u)) w v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (R j w v5))) (e577 (s y (T (b z (1:X)) u)) z))) (e5321 x y z u w v5)))
theorem e5323 [Identities X] (x y z : X) : (b (R (x*y) (K y x) (K x z)) (y*(T x z))) = ((K y x)*(K x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (x*y) (K y x) (K x z)) j)) (e2442 y x z))) (e1944 x y (K x z)))
theorem e5324 [Identities X] (x y z : X) : (b (x*y) (y*(T x z))) = ((K y x)*(K x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(T x z)))) (e3063 (x*y) y x z))) (e5323 x y z))
theorem e5325 [Identities X] (x y : X) : (b (x*y) (y*(T x (s y x)))) = (a x (s y x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e3850 x y))) (e1412 x y x))
theorem e5326 [Identities X] (x y : X) : (b (x*y) (y*(T x (b x y)))) = (a x (s y x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (y*j))) (e2238 x y))) (e5325 x y))
theorem e5327 [Identities X] (x y : X) : ((K x y)*(K y (b y x))) = (a y (s x y) y) :=
  (Eq.trans (Eq.symm (e5324 y x (b y x))) (e5326 y x))
theorem e5328 [Identities X] (x y : X) : ((K x y)*(K (x*y) x)) = (b x (R x y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3594 x y))) (e2704 x y (K (x*y) x))))
theorem e5329 [Identities X] (x y : X) : ((K (x*y) x)*(K x y)) = (b x (R x y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5328 x y)) (e2653 x y (x*y))))
theorem e5330 [Identities X] (x y : X) : (b x (R x (b x y) x)) = ((K y x)*(K x (b x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K j x)*(K x (b x y)))) (e3 x y))) (e5329 x (b x y))))
theorem e5331 [Identities X] (x y : X) : (b x (R x (b x y) x)) = (a x (s y x) x) :=
  (Eq.trans (e5330 x y) (e5327 y x))
theorem e5332 [Identities X] (x y : X) : (a x (s (x*y) x) x) = (b x (R x y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (R x j x))) (e9 x y))) (e5331 x (x*y))))
theorem e5333 [Identities X] (x y : X) : (b x (R x (T y x) x)) = (a x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j x)) (e65 x y))) (e5332 x (T y x))))
theorem e5334 [Identities X] (x y : X) : (b x (R x y x)) = (a x y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e2330 x y))) (e5333 x y))
theorem e5335 [Identities X] (x y : X) : ((K x y)*(K (x*y) x)) = (a x y x) :=
  (Eq.trans (e5328 x y) (e5334 x y))
theorem e5336 [Identities X] (x y : X) : ((K x (x*y))*(a x y x)) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (x*y))*j)) (e5335 x y))) (e3117 x (x*y) y))
theorem e5337 [Identities X] (x y z u w : X) : (K (R (s (x*y) x) z u) (T w (y*x))) = (K (R (L y x y) z u) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R j z u) w)) (e176 x y))) (e3980 (s (x*y) x) (y*x) z u w)))
theorem e5338 [Identities X] (x y z u w : X) : (K (R (s (x*y) x) z u) (T w (y*x))) = (K (L (R y z u) x y) w) :=
  (Eq.trans (e5337 x y z u w) (congrArg (fun j : X => (K j w)) (e168 y x y z u)))
theorem e5339 [Identities X] (x y z u w : X) : (K (R (s (x*y) x) z u) w) = (K (R y z u) (T w x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (Eq.symm (e58 x y z u)))) (e2601 x (R y z u) w))
theorem e5340 [Identities X] (x y z u w : X) : (K (R x y z) (T (T u (x*w)) w)) = (K (L (R x y z) w x) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e5338 w x y z u)) (e5339 w x y z (T u (x*w)))))
theorem e5341 [Identities X] (x y z u w : X) : (K (R x y z) (T (T u w) (x*w))) = (K (L (R x y z) w x) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R x y z) j)) (e63 u (x*w) w))) (e5340 x y z u w))
theorem e5342 [Identities X] (x y z u w : X) : (K (R x y z) (T u (x*w))) = (K (R x y z) (T u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R x y z) (T u j))) (e9 x w))) (e4409 x y z u (x*w))))
theorem e5343 [Identities X] (x y z u w : X) : (K (R x y z) (T (T u w) w)) = (K (L (R x y z) w x) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e5341 x y z u w)) (e5342 x y z (T u w) w)))
theorem e5344 [Identities X] (x y z u w : X) : (K (L (R x y z) u x) w) = (K (R x y z) w) :=
  (Eq.trans (Eq.symm (e5343 x y z w u)) (e3181 (R x y z) w u))
theorem e5345 [Identities X] (x y z u w : X) : (K (R (L x y x) z u) w) = (K (R x z u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (Eq.symm (e168 x y x z u)))) (e5344 x z u y w))
theorem e5346 [Identities X] (x y z : X) : (T (s x (L y z y)) y) = (b (L y z y) x) :=
  (Eq.trans (Eq.symm (e2493 (s x (L y z y)) y z)) (e43 x (L y z y)))
theorem e5347 [Identities X] (x y z : X) : ((s x (L y z y))*y) = (y*(b (L y z y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e5346 x y z))) (e23 y (s x (L y z y)))))
theorem e5348 [Identities X] (x y z u : X) : ((s x (L y z y))*y) = (y*u) → (b (L y z y) x) = u :=
  fun h1 => (e24 y (b (L y z y) x) u (Eq.trans (Eq.symm (e5347 x y z)) h1))
theorem e5349 [Identities X] (x y z : X) : ((s x y)*(K z y)) = (s x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e3030 (s x y) z y))) (e712 x ((s x y)*(K z y)) y)))
theorem e5350 [Identities X] (x y z u : X) : ((s x y)*((K y z)*(K u y))) = ((s x (T y u))*(K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y z))) (e5349 x y u))) (e2666 (s x y) u y z)))
theorem e5351 [Identities X] (x y z u : X) : ((T x y)*(L (T y x) z u)) = ((L y z u)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(L j z u))) (e1744 y x))) (e77 (T x y) y z u))
theorem e5352 [Identities X] (x y : X) : ((T x y)*(T y (y*x))) = ((L y x y)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e152 y x))) (e5351 x y x y))
theorem e5353 [Identities X] (x y : X) : (b (L x y x) (s (x*(y*x)) x)) = y :=
  (e117 (L x y x) y (s (x*(y*x)) x) (Eq.symm (e2297 x y)))
theorem e5354 [Identities X] (x y z : X) : ((s (x*y) z)*(L z y x)) = (s (x*(y*z)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (e37 x y z))) (e3598 (x*y) z y x)))
theorem e5355 [Identities X] (x y z : X) : (b (L x y z) (s (z*(y*x)) x)) = (T (s (z*y) x) (L x y z)) :=
  (Eq.symm (Eq.trans (e13 (s (z*y) x) (L x y z)) (congrArg (fun j : X => (b (L x y z) j)) (e5354 z y x))))
theorem e5356 [Identities X] (x y : X) : (T (s (x*y) x) (L x y x)) = y :=
  (Eq.symm (Eq.trans (Eq.symm (e5353 x y)) (e5355 x y x)))
theorem e5357 [Identities X] (x y : X) : (T x (L y x y)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e5356 y x))) (e64 y x (L y x y))))
theorem e5358 [Identities X] (x y : X) : ((L x y x)*(T y x)) = (y*(L x y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y x)*j)) (e5357 y x))) (e23 (L x y x) y))
theorem e5359 [Identities X] (x y : X) : ((T x y)*(T y (y*x))) = (x*(L y x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5352 x y))) (e5358 y x))
theorem e5360 [Identities X] (x y : X) : ((K x y)*(T y (y*x))) = (L y x y) :=
  (e2 x (L y x y) ((T x y)*(T y (y*x))) ((K x y)*(T y (y*x))) (Eq.symm (e5359 x y)) (e2560 x y (T y (y*x))))
theorem e5361 [Identities X] (x y z : X) : ((s x (T y (y*z)))*(K y z)) = (s x (L y z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e5360 z y))) (e5288 x z y (y*z))))
theorem e5362 [Identities X] (x y z : X) : ((s x y)*((K y z)*(K (y*z) y))) = (s x (L y z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5350 x y z (y*z)))) (e5361 x y z))
theorem e5363 [Identities X] (x y z : X) : ((s x y)*(a y z y)) = (s x (L y z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e5335 y z))) (e5362 x y z))
theorem e5364 [Identities X] (x y z : X) : (s (x*y) (L y z y)) = (x*(a y z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a y z y))) (e15 x y))) (e5363 (x*y) y z)))
theorem e5365 [Identities X] (x y z u : X) : (s (x*y) (L y z u)) = ((s x (L y z u))*y) :=
  (e718 x (L y z u) y ((s x (L y z u))*y) (L y z u) (e172 (s x (L y z u)) y z u))
theorem e5366 [Identities X] (x y z : X) : ((s x (L y z y))*y) = (x*(a y z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5364 x y z)) (e5365 x y z y)))
theorem e5367 [Identities X] (x y : X) : (b (L x y x) x) = (a x y x) :=
  (e5348 x x y (a x y x) (e5366 x x y))
theorem e5368 [Identities X] (x y : X) : (b (L x y x) (1:X)) = (b x (a x y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e5367 x y))) (e3421 x y x)))
theorem e5369 (x y : X) : (s ((x*(1:X))*y) y) = (R x (1:X) y) :=
  (Eq.symm (Eq.trans (e48 x (1:X) y) (congrArg (fun j : X => (s ((x*(1:X))*y) j)) (e8 y))))
theorem e5370 (x y : X) : (s (x*y) y) = (R x (1:X) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*y) y)) (e11 x))) (e5369 x y))
theorem e5371 (x y : X) : (R x (1:X) y) = x :=
  (Eq.trans (Eq.symm (e5370 x y)) (e15 x y))
theorem e5372 [Identities X] (x y z : X) : (K (R x (b x (1:X)) y) z) = (K x z) :=
  (Eq.trans (Eq.symm (Eq.symm (e3990 x (1:X) y z))) (e5371 (K x z) y))
theorem e5373 [Identities X] (x y z u : X) : (K (R (L x y x) (b x (a x y x)) z) u) = (K (L x y x) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R (L x y x) j z) u)) (e5368 x y))) (e5372 (L x y x) z u))
theorem e5374 [Identities X] (x y z u : X) : (K (R x (b x (a x y x)) z) u) = (K (L x y x) u) :=
  (Eq.trans (Eq.symm (e5345 x y (b x (a x y x)) z u)) (e5373 x y z u))
theorem e5375 [Identities X] (x y z u : X) : (K (R x (b x (a x y x)) z) u) = (K x u) :=
  (Eq.trans (Eq.symm (Eq.symm (e5374 x y z u))) (e2512 x y u))
theorem e5376 [Identities X] (x y z u : X) : (R (K x y) (a x z x) u) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e5375 x z u y)) (e3990 x (a x z x) u y)))
theorem e5377 [Identities X] (x y z u : X) : (((K x y)*(a x z x))*u) = ((K x y)*((a x z x)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((a x z x)*u))) (e5376 x y z u))) (e72 (K x y) (a x z x) u)))
theorem e5378 [Identities X] (x y z : X) : ((K x (x*y))*((a x y x)*z)) = ((K x y)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e5336 x y))) (e5377 x (x*y) y z)))
theorem e5379 [Identities X] (x y z u : X) : ((K x (x*y))*z) = ((K x y)*u) → ((a x y x)*u) = z :=
  fun h1 => (e24 (K x (x*y)) ((a x y x)*u) z (Eq.trans (e5378 x y u) (Eq.symm h1)))
theorem e5380 [Identities X] (x y : X) : ((T x (x*y))*(K y x)) = (L x y x) :=
  (Eq.trans (e3593 x (x*y) y) (e5360 y x))
theorem e5381 [Identities X] (x y z : X) : ((R x y z)*(y*(b (b z (1:X)) (1:X)))) = ((x*y)*(b (b z (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(b (b z (1:X)) (1:X))))) (e4693 x y z))) (e72 x y (b (b z (1:X)) (1:X))))
theorem e5382 [Identities X] (x y z u : X) : ((x*y)*(b (b z (1:X)) (1:X))) = (u*(y*(b (b z (1:X)) (1:X)))) → (R x y z) = u :=
  fun h1 => (e18 (R x y z) (y*(b (b z (1:X)) (1:X))) u (Eq.trans (e5381 x y z) h1))
theorem e5383 [Identities X] (x y z u : X) : (((K x y)*(T y z))*u) = ((K x y)*((T y z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((T y z)*u))) (e5244 x y z u))) (e72 (K x y) (T y z) u)))
theorem e5384 [Identities X] (x y z u : X) : (L x (T y z) (K u y)) = x :=
  (e230 (K u y) (T y z) x x (e5383 u y z x))
theorem e5385 [Identities X] (x y z u w : X) : (L x (T (T y z) u) (K w y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (T (T y z) u) j)) (e3587 z w y))) (e5384 x (T y z) u (s (z*w) z)))
theorem e5386 [Identities X] (x y z u w : X) : (((K x y)*(T (T y z) u))*w) = ((K x y)*((T (T y z) u)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*(T (T y z) u))*j)) (e5385 w y z u x))) (e37 (K x y) (T (T y z) u) w))
theorem e5387 [Identities X] (x y z u w : X) : (R (K x y) (T (T y z) u) w) = (K x y) :=
  (e5382 (K x y) (T (T y z) u) w (K x y) (e5386 x y z u (b (b w (1:X)) (1:X))))
theorem e5388 (x y z : X) : (b (R x (T y x) (b (y*x) z)) z) = ((T y x)*(b (y*x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j (T y x) (b (y*x) z)) z)) (e450 y x))) (e1773 (y*x) (T y x) z))
theorem e5389 [Identities X] (x y z u : X) : ((T (T x y) (K z x))*(b ((T x y)*(K z x)) u)) = (b (K z x) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e5387 z x y (K z x) (b ((T x y)*(K z x)) u)))) (e5388 (K z x) (T x y) u)))
theorem e5390 [Identities X] (x y z u : X) : ((T (T x y) (K z x))*(b ((T x y)*(K z x)) u)) = ((K x z)*u) :=
  (Eq.trans (Eq.symm (Eq.symm (e5389 x y z u))) (e2524 z x u))
theorem e5391 [Identities X] (x y z u : X) : ((T (T x (K y x)) (z*x))*(b ((T x (x*z))*(K y x)) u)) = ((K x y)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b ((T x (x*z))*(K y x)) u))) (e4259 x z (K y x)))) (e5390 x (x*z) y u))
theorem e5392 [Identities X] (x y z u : X) : ((T x (y*x))*(b ((T x (x*y))*(K z x)) u)) = ((K x z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T j (y*x))*(b ((T x (x*y))*(K z x)) u))) (e1070 x z))) (e5391 x z y u))
theorem e5393 [Identities X] (x y z : X) : ((T x (y*x))*(b (L x y x) z)) = ((K x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (y*x))*(b j z))) (e5380 x y))) (e5392 x y y z))
theorem e5394 [Identities X] (x y z : X) : ((T x (x*y))*(b (L x y x) z)) = ((K x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (L x y x) z))) (e2674 x y))) (e5393 x y z))
theorem e5395 [Identities X] (x y z : X) : (x*(b (L x y x) z)) = (z*(a x y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5366 z x y)) (e5347 z x y)))
theorem e5396 [Identities X] (x y z u : X) : ((K x y)*(z*(a x u x))) = ((T x y)*(b (L x u x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e5395 x u z))) (e2577 x y (b (L x u x) z)))
theorem e5397 [Identities X] (x y z : X) : ((K x (x*y))*(z*(a x y x))) = ((K x y)*z) :=
  (Eq.trans (e5396 x (x*y) z y) (e5394 x y z))
theorem e5398 [Identities X] (x y z : X) : ((a x y x)*z) = (z*(a x y x)) :=
  (e5379 x y (z*(a x y x)) z (e5397 x y z))
theorem e5399 [Identities X] (x y z : X) : ((T x (T y z))*(T y x)) = (y*(T x (T y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (T y z))*j)) (e4921 y x z))) (e23 (T x (T y z)) y))
theorem e5400 [Identities X] (x y z u : X) : ((T x (T y z))*u) = (y*(T x (T y z))) → (T y x) = u :=
  fun h1 => (e24 (T x (T y z)) (T y x) u (Eq.trans (e5399 x y z) (Eq.symm h1)))
theorem e5401 [Identities X] (x y z : X) : (T (a x y x) z) = (a x y x) :=
  (e5400 z (a x y x) (1:X) (a x y x) (Eq.symm (e5398 x y (T z (T (a x y x) (1:X))))))
theorem e5402 [Identities X] (x y z u w : X) : ((R (a x y x) z u)*w) = (w*(R (a x y x) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (w*(R j z u))) (e5401 x y w))) (e56 w (a x y x) z u)))
theorem e5403 [Identities X] (x y z u w : X) : (T x (R (a y z y) u w)) = x :=
  (e447 (R (a y z y) u w) x (T x (R (a y z y) u w)) (e5402 y z u w (T x (R (a y z y) u w))))
theorem e5404 [Identities X] (x y z u : X) : ((K (L x y z) u)*(L x y z)) = (L (T x u) y z) :=
  (Eq.symm (Eq.trans (e41 x u y z) (e2563 (L x y z) u)))
theorem e5405 [Identities X] (x y z : X) : ((K x y)*(L x z x)) = (L (T x y) z x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L x z x))) (e2512 x z y))) (e5404 x z x y))
theorem e5406 [Identities X] (x y z u : X) : ((L x y z)*(K x u)) = ((K x u)*(L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x u)*(L j y z))) (e2566 x u))) (e77 (K x u) x y z)))
theorem e5407 [Identities X] (x y z : X) : ((L x y x)*(K x z)) = (L (T x z) y x) :=
  (Eq.trans (e5406 x y x z) (e5405 x z y))
theorem e5408 [Identities X] (x y z u : X) : (L ((K x y)*(b z u)) (K y x) z) = (b (z*(K y x)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (K y x) z)) (e2524 y x (b z u)))) (e212 (K y x) z u))
theorem e5409 [Identities X] (x y z u w : X) : (((L x y z)*(K x u))*w) = ((L x y z)*((K x u)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j y z)*((K x u)*w))) (e1938 x u w))) (e169 x (K x u) w y z)))
theorem e5410 [Identities X] (x y z u w : X) : (L x (K y z) (L y u w)) = x :=
  (e230 (L y u w) (K y z) x x (e5409 y u w z x))
theorem e5411 [Identities X] (x y z u w : X) : (b ((L x y z)*(K x u)) w) = ((K u x)*(b (L x y z) w)) :=
  (Eq.trans (Eq.symm (e5408 u x (L x y z) w)) (e5410 ((K u x)*(b (L x y z) w)) x u y z))
theorem e5412 [Identities X] (x y z u : X) : ((K x y)*(b (L y z y) u)) = (b (L (T y x) z y) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e5407 y z x))) (e5411 y z y x u)))
theorem e5413 [Identities X] (x y z u : X) : ((T x y)*(b (L (T x y) z x) u)) = (x*(b (L x z x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e5412 y x z u))) (e3937 x y (b (L x z x) u)))
theorem e5414 [Identities X] (x y z u : X) : ((T x y)*(b (L (T x y) z x) u)) = (u*(a x z x)) :=
  (Eq.trans (e5413 x y z u) (e5395 x z u))
theorem e5415 [Identities X] (x y z : X) : ((R x y x)*(T z x)) = (z*(R x y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y x)*j)) (e2494 z x y))) (e23 (R x y x) z))
theorem e5416 [Identities X] (x y z : X) : ((R x y x)*(b x z)) = ((s z x)*(R x y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y x)*j)) (e43 z x))) (e5415 x y (s z x)))
theorem e5417 [Identities X] (x y z u : X) : ((K x (R y z y))*((s u y)*(R y z y))) = ((R y z y)*((K x (R y z y))*(b y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (R y z y))*j)) (e5416 y z u))) (e3474 x (R y z y) (b y u)))
theorem e5418 [Identities X] (x y z u : X) : ((R x y x)*((K z (R x y x))*(b x u))) = ((K z x)*((s u x)*(R x y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((s u x)*(R x y x)))) (e3456 z x y))) (e5417 z x y u)))
theorem e5419 [Identities X] (x y z u : X) : ((R x y x)*((K z x)*(b x u))) = ((K z x)*((s u x)*(R x y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x y x)*(j*(b x u)))) (e3456 z x y))) (e5418 x y z u))
theorem e5420 [Identities X] (x y z u : X) : ((K x y)*((s z y)*(R y u y))) = ((R y u y)*(b (T y x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R y u y)*j)) (e2842 x y z))) (e5419 y u x z)))
theorem e5421 [Identities X] (x y z : X) : (s x (a y z y)) = (b (a y z y) x) :=
  (e699 (a y z y) x (b (a y z y) x) (a y z y) (e5398 y z (b (a y z y) x)))
theorem e5422 [Identities X] (x y z u : X) : (R x (K y z) (K u y)) = x :=
  (e830 x (K y z) (K u y) x (e4609 x y z u))
theorem e5423 [Identities X] (x y z u : X) : (b (R (x*(K y z)) (K y u) (K z y)) (x*(K y u))) = ((K y u)*(K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (x*(K y z)) (K y u) (K z y)) j)) (e3027 x y z u))) (e809 (x*(K y z)) (K y u) (K z y)))
theorem e5424 [Identities X] (x y z u : X) : (b (x*(K y z)) (x*(K y u))) = ((K y u)*(K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(K y u)))) (e5422 (x*(K y z)) y u z))) (e5423 x y z u))
theorem e5425 [Identities X] (x y z : X) : (L (a x y x) (K x (x*y)) z) = (b (z*(K x (x*y))) (z*(K x y))) :=
  (Eq.trans (e30 (a x y x) (K x (x*y)) z) (congrArg (fun j : X => (b (z*(K x (x*y))) (z*j))) (e5336 x y)))
theorem e5426 [Identities X] (x y z : X) : (L (a x y x) (K x (x*y)) z) = ((K x y)*(K (x*y) x)) :=
  (Eq.trans (e5425 x y z) (e5424 z x (x*y) y))
theorem e5427 [Identities X] (x y z : X) : (L (a x y x) (K x (x*y)) z) = (a x y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e5426 x y z))) (e5335 x y))
theorem e5428 [Identities X] (x y z : X) : ((s x ((K y (y*z))*(a y z y)))*(K y (y*z))) = (s x (a y z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e5427 y z (s x ((K y (y*z))*(a y z y)))))) (e4614 x (a y z y) (K y (y*z)))))
theorem e5429 [Identities X] (x y z : X) : ((s x ((K y (y*z))*(a y z y)))*(K y (y*z))) = (b (a y z y) x) :=
  (Eq.trans (e5428 x y z) (e5421 x y z))
theorem e5430 [Identities X] (x y z : X) : ((s x (K y z))*(K y (y*z))) = (b (a y z y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x j)*(K y (y*z)))) (e5336 y z))) (e5429 x y z))
theorem e5431 [Identities X] (x y z : X) : ((x*(K y z))*(K z (z*y))) = (b (a z y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (z*y)))) (e2795 x z y))) (e5430 x z y))
theorem e5432 [Identities X] (x y z : X) : ((s x (T y z))*(K y (y*z))) = (s x (R y z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e3592 y z))) (e5288 x (y*z) y z)))
theorem e5433 [Identities X] (x y z : X) : ((s x (T y z))*(T y (y*z))) = ((s x (R y z y))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e5432 x y z))) (e2445 (s x (T y z)) y (y*z))))
theorem e5434 [Identities X] (x y z u : X) : ((s x (T y z))*(T y u)) = ((x*(K z y))*(K y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y u))) (e2709 x y z))) (e2442 (s x (T y z)) y u)))
theorem e5435 [Identities X] (x y z : X) : ((x*(K y z))*(K z (z*y))) = ((s x (R z y z))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (e5433 x z y)) (e5434 x z y (z*y))))
theorem e5436 [Identities X] (x y z : X) : ((s x (R y z y))*y) = (b (a y z y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e5431 x z y)) (e5435 x z y)))
theorem e5437 [Identities X] (x y z : X) : ((s x (R y z y))*y) = (s x (a y z y)) :=
  (Eq.symm (Eq.trans (e5421 x y z) (Eq.symm (e5436 x y z))))
theorem e5438 [Identities X] (x y z : X) : (s (x*(a y z y)) (R y z y)) = (s x y) :=
  (e16 (s x y) y (s (x*(a y z y)) (a y z y)) (s (x*(a y z y)) (R y z y)) (Eq.symm (e22 x (a y z y) y)) (e5437 (x*(a y z y)) y z))
theorem e5439 [Identities X] (x y z : X) : ((s x y)*(R y z y)) = (x*(a y z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R y z y))) (e5438 x y z))) (e17 (x*(a y z y)) (R y z y)))
theorem e5440 [Identities X] (x y z : X) : ((K x y)*((T y x)*z)) = (y*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((T y x)*z))) (Eq.symm (e2347 x y)))) (e1778 y x z))
theorem e5441 [Identities X] (x y z u : X) : ((K x y)*(z*(a y u y))) = (y*(b (L (T y x) u y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e5414 y x u z))) (e5440 x y (b (L (T y x) u y) z)))
theorem e5442 [Identities X] (x y z u : X) : ((K x y)*((s z y)*(R y u y))) = (y*(b (L (T y x) u y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e5439 z y u)))) (e5441 x y z u))
theorem e5443 [Identities X] (x y z u : X) : ((R x y x)*(b (T x z) u)) = (x*(b (L (T x z) y x) u)) :=
  (Eq.trans (Eq.symm (e5420 z x u y)) (e5442 z x u y))
theorem e5444 [Identities X] (x y z u : X) : (s ((R x y z)*u) ((R x y z)*(b x u))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((R x y z)*u) j)) (e1355 x y z u))) (e165 ((R x y z)*u) x))
theorem e5445 [Identities X] (x y z u w : X) : ((K x y)*((R y z u)*((K y x)*w))) = ((R y z u)*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*((R y z u)*((K y x)*w)))) (e5444 y z u w))) (e3942 x (R y z u) w y))
theorem e5446 [Identities X] (x y z u w : X) : ((R x y z)*((K x u)*w)) = ((K x u)*((R x y z)*w)) :=
  (Eq.symm (e2616 u x ((R x y z)*((K x u)*w)) ((R x y z)*w) (e5445 u x y z w)))
theorem e5447 [Identities X] (x y z u : X) : (b x y) = ((K x z)*u) → (b (T x z) y) = u :=
  fun h1 => (e24 (K x z) (b (T x z) y) u (Eq.trans (e2705 x z y) h1))
theorem e5448 [Identities X] (x y z : X) : ((K x y)*(b x (R x z x))) = (b x (R (T x y) z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (R x z x)))) (e2513 x z y))) (e4797 x z x y))
theorem e5449 [Identities X] (x y z : X) : (b x (R (T x y) z x)) = ((K x y)*(a x z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e5334 x z))) (e5448 x y z)))
theorem e5450 [Identities X] (x y z : X) : (b (T x y) (R (T x y) z x)) = (a x z x) :=
  (e5447 x (R (T x y) z x) y (a x z x) (e5449 x y z))
theorem e5451 [Identities X] (x y z : X) : ((T x y)*(a x z x)) = (R (T x y) z x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e5450 x y z))) (e3 (T x y) (R (T x y) z x)))
theorem e5452 [Identities X] (x y z : X) : ((T x y)*(b x (R x z x))) = (R (T x y) z x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (Eq.symm (e5334 x z)))) (e5451 x y z))
theorem e5453 [Identities X] (x y z u : X) : ((R x y z)*(K x u)) = ((K x u)*(R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x u)*(R j y z))) (e2566 x u))) (e56 (K x u) x y z)))
theorem e5454 [Identities X] (x y z u : X) : ((T x y)*(b x (R x z u))) = ((R x z u)*(K x y)) :=
  (Eq.symm (Eq.trans (e5453 x z u y) (Eq.symm (e2768 x y (R x z u)))))
theorem e5455 [Identities X] (x y z : X) : ((R x y x)*(K x z)) = (R (T x z) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e5452 x z y)) (e5454 x z y x)))
theorem e5456 [Identities X] (x y z u w : X) : (((R x y z)*(K x u))*w) = ((R x y z)*((K x u)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R j y z)*((K x u)*w))) (e1938 x u w))) (e921 x (K x u) w y z)))
theorem e5457 [Identities X] (x y z u : X) : ((R x y x)*((K x z)*u)) = ((R (T x z) y x)*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e5455 x y z))) (e5456 x y x z u)))
theorem e5458 [Identities X] (x y z u : X) : ((K x y)*((R x z x)*u)) = ((R (T x y) z x)*u) :=
  (Eq.trans (Eq.symm (e5446 x z x y u)) (e5457 x z y u))
theorem e5459 [Identities X] (x y z u w : X) : ((K x y)*(x*(b (L (T x z) u x) w))) = ((R (T x y) u x)*(b (T x z) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e5443 x u z w))) (e5458 x y u (b (T x z) w)))
theorem e5460 [Identities X] (x y z u w : X) : ((R (T x y) z x)*(b (T x u) w)) = ((T x y)*(b (L (T x u) z x) w)) :=
  (Eq.trans (Eq.symm (e5459 x y u z w)) (e2577 x y (b (L (T x u) z x) w)))
theorem e5461 [Identities X] (x y : X) : (K (b (b x (1:X)) y) y) = (K (x*y) y) :=
  (Eq.trans (e3719 x (1:X) y) (congrArg (fun j : X => (K j y)) (e10 (x*y))))
theorem e5462 [Identities X] (x y : X) : (K (b (b x (1:X)) y) y) = (K (y*x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (y*j) y)) (e165 (1:X) x))) (e3712 y (b x (1:X)))))
theorem e5463 [Identities X] (x y : X) : (K (x*y) y) = (K (y*x) y) :=
  (Eq.trans (Eq.symm (e5461 x y)) (e5462 x y))
theorem e5464 [Identities X] (x y z u : X) : (b (R x y z) (x*((R x y z)*u))) = (x*u) :=
  (e117 (R x y z) (x*u) (x*((R x y z)*u)) (e766 x y z u))
theorem e5465 [Identities X] (x y : X) : (s (T x y) (x*y)) = (R (s (1:X) y) y x) :=
  (Eq.symm (Eq.trans (e293 y x) (Eq.symm (e4907 x y))))
theorem e5466 (x y : X) : (R (s (1:X) x) x (T y x)) = (s (T y x) (y*x)) :=
  (Eq.trans (e293 x (T y x)) (congrArg (fun j : X => (s (T y x) j)) (e23 x y)))
theorem e5467 [Identities X] (x y : X) : (R (s (1:X) x) x (T y x)) = (R (s (1:X) x) x y) :=
  (Eq.trans (e5466 x y) (e5465 y x))
theorem e5468 [Identities X] (x y : X) : (R (s (1:X) x) x (s y x)) = (R (s (1:X) x) x (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s (1:X) x) x j)) (e43 y x))) (e5467 x (s y x))))
theorem e5469 [Identities X] (x y : X) : (R (s (1:X) x) x (s y x)) = (s (b x y) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e5468 x y))) (e635 x y))
theorem e5470 [Identities X] (x y : X) : (s (s x y) (y*(s x y))) = (s (b y x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e5469 y x)) (e293 y (s x y))))
theorem e5471 [Identities X] (x y : X) : ((s (b x y) y)*(x*(s y x))) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*(s y x)))) (e5470 y x))) (e17 (s y x) (x*(s y x))))
theorem e5472 [Identities X] (x y : X) : (s ((b x (1:X))*y) (b x (1:X))) = (y*(x*(T (b x (1:X)) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e1130 x y))) (e1618 y (b x (1:X)))))
theorem e5473 [Identities X] (x y : X) : (s ((b (x*y) (1:X))*x) (b (x*y) (1:X))) = (x*(((b x (s (1:X) y))*x)*y)) :=
  (Eq.trans (e5472 (x*y) x) (congrArg (fun j : X => (x*j)) (e1189 x y (1:X))))
theorem e5474 [Identities X] (x y z : X) : (s ((b (x*y) (1:X))*x) (b (x*y) (1:X))) = (x*z) → (((b x (s (1:X) y))*x)*y) = z :=
  fun h1 => (e24 x (((b x (s (1:X) y))*x)*y) z (Eq.trans (Eq.symm (e5473 x y)) h1))
theorem e5475 [Identities X] (x y : X) : (((b x (s (1:X) y))*x)*y) = (K (b (x*y) (1:X)) x) :=
  (e5474 x y (K (b (x*y) (1:X)) x) (e2350 (b (x*y) (1:X)) x))
theorem e5476 [Identities X] (x y : X) : (((b x (s (1:X) y))*x)*y) = (K (b y (b x (1:X))) x) :=
  (Eq.trans (e5475 x y) (e4497 x y))
theorem e5477 [Identities X] (x y z : X) : (((b x (R (s (1:X) y) y z))*x)*(y*z)) = ((y*z)*((b x (b (y*z) z))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x j)*x)*(y*z))) (Eq.symm (e293 y z)))) (e2363 x z (y*z)))
theorem e5478 [Identities X] (x y z : X) : ((R ((b x (s (1:X) y))*x) y z)*(y*z)) = ((y*z)*((b x (b (y*z) z))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (Eq.symm (e1602 x (s (1:X) y) y z)))) (e5477 x y z))
theorem e5479 [Identities X] (x y z : X) : ((x*y)*((b z (b (x*y) y))*z)) = ((((b z (s (1:X) x))*z)*x)*y) :=
  (Eq.trans (Eq.symm (e5478 z x y)) (e72 ((b z (s (1:X) x))*z) x y))
theorem e5480 [Identities X] (x y z : X) : ((x*y)*((b z (b (x*y) y))*z)) = ((K (b x (b z (1:X))) z)*y) :=
  (Eq.trans (e5479 x y z) (congrArg (fun j : X => (j*y)) (e5476 z x)))
theorem e5481 [Identities X] (x y z : X) : (R ((b x (s y z))*x) z (b z (1:X))) = ((b x (y*(b z (1:X))))*x) :=
  (Eq.trans (e1602 x (s y z) z (b z (1:X))) (congrArg (fun j : X => ((b x j)*x)) (e910 y z)))
theorem e5482 [Identities X] (x y z : X) : (s ((b x (y*(b z (1:X))))*x) (b z (1:X))) = (((b x (s y z))*x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b z (1:X)))) (e5481 x y z))) (e315 ((b x (s y z))*x) z))
theorem e5483 [Identities X] (x y z : X) : (s ((b x (y*(b z (1:X))))*x) (b z (1:X))) = (z*((b x (b z y))*x)) :=
  (Eq.trans (e5482 x y z) (e2363 x y z))
theorem e5484 [Identities X] (x y z : X) : (s x (s ((b y (x*z))*y) z)) = (K y (s x (s y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e3914 y z x))) (e2833 x (s y z) y))
theorem e5485 [Identities X] (x y z : X) : (s x (y*((b z (b y x))*z))) = (K z (s x (s z (b y (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e5483 z x y))) (e5484 x z (b y (1:X))))
theorem e5486 [Identities X] (x y z : X) : (K x (s y (s x (b (z*y) (1:X))))) = (s y ((K (b z (b x (1:X))) x)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s y j)) (e5480 z y x))) (e5485 y (z*y) x)))
theorem e5487 [Identities X] (x y z : X) : (K x (s y (s x (b (z*y) (1:X))))) = (K x (b z (b x (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e5486 x y z))) (e2831 y (b z (b x (1:X))) x))
theorem e5488 [Identities X] (x y z : X) : (s x (((b y (s x z))*y)*z)) = (K y (s x (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e1189 y z x))) (e2833 x (y*z) y))
theorem e5489 [Identities X] (x y z : X) : (s x (y*((b z (b y x))*z))) = (K z (s x (z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e2363 z x y))) (e5488 x z y))
theorem e5490 [Identities X] (x y z : X) : (K x (s y (s x (b z (1:X))))) = (K x (s y (x*z))) :=
  (Eq.trans (Eq.symm (e5485 y z x)) (e5489 y z x))
theorem e5491 [Identities X] (x y z : X) : (K x (s y (x*(z*y)))) = (K x (b z (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5487 x y z)) (e5490 x y (z*y))))
theorem e5492 [Identities X] (x y z : X) : (K x (s y ((z*y)*x))) = (K x (b z (b x (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4022 x y (z*y)))) (e5491 x y z))
theorem e5493 [Identities X] (x y z : X) : (K x (s (y*(s z y)) ((s z y)*x))) = (K x (b (s (b y z) z) (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (y*(s z y)) (j*x)))) (e5471 y z))) (e5492 x (y*(s z y)) (s (b y z) z)))
theorem e5494 [Identities X] (x y z : X) : (K x (b (s y z) (b x (1:X)))) = (K x (s z (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s z (j*x)))) (e17 y z))) (e5492 x z (s y z))))
theorem e5495 [Identities X] (x y z : X) : (K x (s (y*(s z y)) ((s z y)*x))) = (K x (s z ((b y z)*x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e5493 x y z))) (e5494 x (b y z) z))
theorem e5496 [Identities X] (x y z : X) : (K x (R (s y x) x z)) = (K x (s (y*z) (z*x))) :=
  (Eq.symm (Eq.trans (e4022 x (y*z) z) (congrArg (fun j : X => (K x j)) (Eq.symm (e49 y x z)))))
theorem e5497 [Identities X] (x y z u : X) : (K x (R (s y x) z u)) = (K x (R (b x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e133 y x z u))) (e2801 x (R (s y x) z u))))
theorem e5498 [Identities X] (x y z : X) : (K x (R (b x y) x z)) = (K x (s (y*z) (z*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5496 x y z)) (e5497 x y x z)))
theorem e5499 [Identities X] (x y z : X) : (K x (R (b x y) x (s z y))) = (K x (s z ((b y z)*x))) :=
  (Eq.trans (e5498 x y (s z y)) (e5495 x y z))
theorem e5500 [Identities X] (x y z : X) : (K x (R (b x (s y z)) x (s y (s y z)))) = (K x (s y (z*x))) :=
  (Eq.trans (e5499 x (s y z) y) (congrArg (fun j : X => (K x (s y (j*x)))) (e97 y z)))
theorem e5501 [Identities X] (x y z : X) : (K x (s y (z*x))) = (K x (b x (s y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4407 x (b x (s y z)) (s y (s y z)))) (e5500 x y z)))
theorem e5502 [Identities X] (x y z : X) : (K x (s y (x*z))) = (K x (b x (s y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e5501 x y z)) (e4022 x y z)))
theorem e5503 [Identities X] (x y z u : X) : (x*(K x (s y (x*(z*u))))) = (T x (s y ((x*z)*u))) :=
  (Eq.symm (Eq.trans (e2349 x (s y ((x*z)*u))) (congrArg (fun j : X => (x*j)) (e4433 x y z u))))
theorem e5504 [Identities X] (x y z u : X) : (x*(K x (b x (s y (z*u))))) = (T x (s y ((x*z)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e5502 x y (z*u)))) (e5503 x y z u))
theorem e5505 [Identities X] (x y z u : X) : (T x (s y ((x*z)*u))) = (T x (b x (s y (z*u)))) :=
  (Eq.symm (Eq.trans (e2349 x (b x (s y (z*u)))) (e5504 x y z u)))
theorem e5506 (x y z u : X) : (R (s x (R y z u)) (R y z u) (z*u)) = (s (x*(z*u)) ((y*z)*u)) :=
  (Eq.trans (e49 x (R y z u) (z*u)) (congrArg (fun j : X => (s (x*(z*u)) j)) (e72 y z u)))
theorem e5507 [Identities X] (x y z u : X) : (K (R x y z) y) = (K (R x y u) y) :=
  (Eq.trans (e4423 x y z) (Eq.symm (e4423 x y u)))
theorem e5508 [Identities X] (x y z : X) : (x*(K (R x y z) y)) = (T x (R y x z)) :=
  (Eq.symm (Eq.trans (e2349 x (R y x z)) (congrArg (fun j : X => (x*j)) (Eq.symm (e4422 x y z)))))
theorem e5509 [Identities X] (x y z u : X) : (T x (R y x z)) = (x*(K (R x y u) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e5507 x y z u))) (e5508 x y z)))
theorem e5510 [Identities X] (x y z : X) : (x*(K (R x y x) z)) = (T x z) :=
  (Eq.symm (Eq.trans (e2349 x z) (congrArg (fun j : X => (x*j)) (Eq.symm (e2513 x y z)))))
theorem e5511 [Identities X] (x y z : X) : (T x (R y x z)) = (T x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e5509 x y z x))) (e5510 x y y))
theorem e5512 [Identities X] (x y z u : X) : (T (R x y z) (s (u*(y*z)) ((x*y)*z))) = (T (R x y z) (s u (R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (R x y z) j)) (e5506 u x y z))) (e5511 (R x y z) (s u (R x y z)) (y*z)))
theorem e5513 [Identities X] (x y z u : X) : (R (T x (s (y*(z*u)) ((x*z)*u))) z u) = (T (R x z u) (s y (R x z u))) :=
  (Eq.trans (e55 x (s (y*(z*u)) ((x*z)*u)) z u) (e5512 x z u y))
theorem e5514 [Identities X] (x y z u : X) : (R (T x (s (y*(z*u)) ((x*z)*u))) z u) = (T (R x z u) (b (R x z u) y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5513 x y z u))) (e2238 (R x z u) y))
theorem e5515 [Identities X] (x y z u : X) : (R (T x (s (y*(z*u)) ((x*z)*u))) z u) = (R (T x (b (R x z u) y)) z u) :=
  (Eq.symm (Eq.trans (e55 x (b (R x z u) y) z u) (Eq.symm (e5514 x y z u))))
theorem e5516 [Identities X] (x y z u : X) : (R (T x (b x (s (y*(z*u)) (z*u)))) z u) = (R (T x (b (R x z u) y)) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e5505 x (y*(z*u)) z u))) (e5515 x y z u))
theorem e5517 [Identities X] (x y z u : X) : (R (T x (b (R x y z) u)) y z) = (R (T x (b x u)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (T x (b x j)) y z)) (e15 u (y*z)))) (e5516 x u y z)))
theorem e5518 [Identities X] (x y z u : X) : (R (T x (b (R x y z) u)) y z) = (b (b (R x y z) u) u) :=
  (Eq.trans (e55 x (b (R x y z) u) y z) (e145 (R x y z) u))
theorem e5519 [Identities X] (x y z u : X) : (R (T x (b x y)) z u) = (b (b (R x z u) y) y) :=
  (Eq.trans (Eq.symm (e5517 x z u y)) (e5518 x z u y))
theorem e5520 [Identities X] (x y z u : X) : (b (b (R x y z) (x*u)) (x*u)) = (R (T x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (T x j) y z)) (e9 x u))) (e5519 x (x*u) y z)))
theorem e5521 [Identities X] (x y z u : X) : (R (T x ((R x y z)*u)) y z) = (b (x*u) (x*((R x y z)*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*((R x y z)*u)))) (e5464 x y z u))) (e5520 x y z ((R x y z)*u))))
theorem e5522 [Identities X] (x y z u : X) : (R (T x ((R x y z)*u)) y z) = (L (T (R x y z) u) u x) :=
  (Eq.trans (Eq.symm (Eq.symm (e5521 x y z u))) (e151 x u (R x y z)))
theorem e5523 [Identities X] (x y z u : X) : (R (T x ((R x y z)*u)) y z) = (L (R (T x u) y z) u x) :=
  (Eq.trans (e5522 x y z u) (congrArg (fun j : X => (L j u x)) (Eq.symm (e55 x u y z))))
theorem e5524 [Identities X] (x y z u : X) : (R (T x ((R x y z)*u)) y z) = (R (T x (x*u)) y z) :=
  (Eq.trans (Eq.symm (Eq.symm (e5523 x y z u))) (e3804 x u y z))
theorem e5525 [Identities X] (x y z u : X) : (b (R (T x y) z u) (R x z u)) = (K y (R x z u)) :=
  (Eq.symm (Eq.trans (e2347 y (R x z u)) (congrArg (fun j : X => (b j (R x z u))) (Eq.symm (e55 x y z u)))))
theorem e5526 [Identities X] (x y z u : X) : (b (R (T x (x*y)) z u) (R x z u)) = (K ((R x z u)*y) (R x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (R x z u))) (e5524 x z u y))) (e5525 x ((R x z u)*y) z u))
theorem e5527 [Identities X] (x y z u : X) : (K ((R x y z)*u) (R x y z)) = (K (x*u) (R x y z)) :=
  (Eq.trans (Eq.symm (e5526 x u y z)) (e5525 x (x*u) y z))
theorem e5528 [Identities X] (x y z u : X) : (K (x*(R y z u)) (R y z u)) = (K (y*x) (R y z u)) :=
  (Eq.trans (e5463 x (R y z u)) (e5527 y z u x))
theorem e5529 [Identities X] (x y z u : X) : (b (R x y z) (R (x*(K u x)) y z)) = (K u (R x y z)) :=
  (Eq.symm (Eq.trans (e3709 u (R x y z)) (congrArg (fun j : X => (b (R x y z) j)) (Eq.symm (e4987 x u y z)))))
theorem e5530 [Identities X] (x y z u w v5 : X) : (K (x*((K y z)*u)) (R y w v5)) = (b (R y w v5) (R (y*(K (x*u) y)) w v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R y w v5) (R (y*j) w v5))) (e3374 x y z u))) (e5529 y w v5 (x*((K y z)*u)))))
theorem e5531 [Identities X] (x y z u w v5 : X) : (K (x*((K y z)*u)) (R y w v5)) = (K (x*u) (R y w v5)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5530 x y z u w v5))) (e5529 y w v5 (x*u)))
theorem e5532 [Identities X] (x y z u : X) : (K (x*y) (R y z u)) = (K (y*x) (R y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (R y z u))) (e3935 x y))) (e5531 x y x y z u)))
theorem e5533 [Identities X] (x y z u : X) : (K (x*(R y z u)) (R y z u)) = (K (x*y) (R y z u)) :=
  (Eq.symm (Eq.trans (e5532 x y z u) (Eq.symm (e5528 x y z u))))
theorem e5534 [Identities X] (x y : X) : (T (x*(K (y*x) x)) y) = (R x y x) :=
  (Eq.symm (Eq.trans (e135 x y x) (congrArg (fun j : X => (T j y)) (e2350 (y*x) x))))
theorem e5535 [Identities X] (x y z u : X) : (T (x*(K (y*x) x)) y) = (R x y (L x z u)) :=
  (Eq.trans (e5534 x y) (Eq.symm (e3574 x y z u)))
theorem e5536 [Identities X] (x y z u w v5 : X) : (T ((R x y z)*(K (u*x) (R x y z))) u) = (R (R x y z) u (L (R x y z) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((R x y z)*j) u)) (e5533 u x y z))) (e5535 (R x y z) u w v5))
theorem e5537 [Identities X] (x y z u w v5 : X) : (T (R (x*(K (y*x) x)) z u) y) = (R (R x z u) y (L (R x z u) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e4988 x z u (y*x)))) (e5536 x z u y w v5))
theorem e5538 [Identities X] (x y z u w v5 : X) : (T (R (x*(K (x*y) x)) z u) y) = (R (R x z u) y (L (R x z u) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (R (x*j) z u) y)) (e5463 y x))) (e5537 x y z u w v5))
theorem e5539 [Identities X] (x y z u w v5 : X) : (R (T (x*(K (x*y) x)) y) z u) = (R (R x z u) y (L (R x z u) w v5)) :=
  (Eq.trans (e55 (x*(K (x*y) x)) y z u) (e5538 x y z u w v5))
theorem e5540 [Identities X] (x y z u w v5 : X) : (R (R x y z) u (L (R x y z) w v5)) = (R (R x u x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e2789 x u))) (e5539 x u y z w v5)))
theorem e5541 [Identities X] (x y z u : X) : (R (R x y z) u (R x y z)) = (R (R x u x) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (R x y z) u j)) (e2343 (R x y z) (1:X)))) (e5540 x y z u (1:X) (1:X)))
theorem e5542 [Identities X] (x y z u : X) : (((R x y (R x z u))*z)*u) = ((R (R x y x) z u)*(z*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*u))) (e5541 x z u y))) (e921 x z u y (R x z u))))
theorem e5543 [Identities X] (x y z u : X) : (((R x y (R x z u))*z)*u) = (((R x y x)*z)*u) :=
  (Eq.trans (Eq.symm (Eq.symm (e5542 x y z u))) (e72 (R x y x) z u))
theorem e5544 [Identities X] (x y z u : X) : ((a x y x)*z) = (z*u) → (a x y x) = u :=
  fun h1 => (e24 z (a x y x) u (Eq.trans (Eq.symm (e5398 x y z)) h1))
theorem e5545 [Identities X] (x y z u w : X) : ((R x y z)*(K x u)) = (w*(R x y z)) → (K x u) = w :=
  fun h1 => (e18 (K x u) (R x y z) w (Eq.trans (Eq.symm (e5453 x y z u)) h1))
theorem e5546 [Identities X] (x y z u : X) : (K x (T y (R x z u))) = (K x y) :=
  (e5545 x z u (T y (R x z u)) (K x y) (e2557 (R x z u) x y))
theorem e5547 [Identities X] (x y z u w : X) : (K ((R (K x y) z u)*w) x) = (K w x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*w) x)) (e5048 x y z u))) (e2748 x (b (R (b y (1:X)) z u) (1:X)) w))
theorem e5548 [Identities X] (x y z u w : X) : (K ((K (R x y z) u)*w) x) = (K w x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*w) x)) (e3991 x u y z))) (e5547 x u (x*y) z w))
theorem e5549 [Identities X] (x y z u w : X) : (K ((T x (R y z u))*w) y) = (K (x*w) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e5440 (R y z u) x w))) (e5548 y z u x ((T x (R y z u))*w))))
theorem e5550 [Identities X] (x y z u w : X) : ((T x y)*z) = ((R x u w)*(K x y)) → (b x (R x u w)) = z :=
  fun h1 => (e24 (T x y) (b x (R x u w)) z (Eq.trans (e5454 x y u w) (Eq.symm h1)))
theorem e5551 [Identities X] (x y z : X) : (T x (R x y z)) = x :=
  (e25 (R x y z) x x (e1303 x y z))
theorem e5552 [Identities X] (x y z u : X) : (K (x*(R y z u)) (T y x)) = (K (x*(R y z u)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*(R y z u)) j)) (e5551 y z u))) (e3579 x (R y z u) y)))
theorem e5553 [Identities X] (x y z u : X) : (s ((x*y)*(R y z u)) (x*(R y z u))) = (y*(K (x*(R y z u)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*(R y z u)))) (e926 x y z u))) (e2350 (x*(R y z u)) y))
theorem e5554 [Identities X] (x y z u : X) : (T (x*(K (y*(R x z u)) x)) y) = (R x y (R x z u)) :=
  (Eq.symm (Eq.trans (e135 x y (R x z u)) (congrArg (fun j : X => (T j y)) (e5553 y x z u))))
theorem e5555 [Identities X] (x y z u : X) : ((T x y)*(K (y*(R x z u)) (T x y))) = (R x y (R x z u)) :=
  (Eq.trans (e3583 x y (y*(R x z u))) (e5554 x y z u))
theorem e5556 [Identities X] (x y z u : X) : ((T x y)*(K (y*(R x z u)) x)) = (R x y (R x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e5552 y x z u))) (e5555 x y z u))
theorem e5557 [Identities X] (x y z : X) : (R x (K y x) z) = x :=
  (e5382 x (K y x) z x (e5144 x y (b (b z (1:X)) (1:X))))
theorem e5558 [Identities X] (x y z u : X) : (((T x y)*(K z x))*u) = ((T x y)*((K z x)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T j y)*((K z x)*u))) (e5557 x z u))) (e359 x (K z x) u y)))
theorem e5559 [Identities X] (x y z u w : X) : ((T x y)*((K (y*(R x z u)) x)*w)) = ((R x y (R x z u))*w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e5556 x y z u))) (e5558 x y (y*(R x z u)) w)))
theorem e5560 [Identities X] (x y z u : X) : ((K (x*(R y z u)) y)*(K y x)) = (b y (R y x (R y z u))) :=
  (Eq.symm (e5550 y x ((K (x*(R y z u)) y)*(K y x)) x (R y z u) (e5559 y x z u (K y x))))
theorem e5561 [Identities X] (x y z u : X) : (b (x*(y*(R x z u))) ((y*(R x z u))*(T x y))) = (b x (R x y (R x z u))) :=
  (Eq.trans (e5324 x (y*(R x z u)) y) (e5560 y x z u))
theorem e5562 [Identities X] (x y z u : X) : (b (x*(y*(R x z u))) ((x*y)*(R x z u))) = (b x (R x y (R x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(R x z u))) j)) (e2318 y x z u))) (e5561 x y z u))
theorem e5563 [Identities X] (x y z u : X) : (b x (R x y (R x z u))) = (a x y (R x z u)) :=
  (Eq.symm (Eq.trans (e267 x y (R x z u)) (e5562 x y z u)))
theorem e5564 [Identities X] (x y z u : X) : ((K (x*(R y z u)) y)*(K y x)) = (a y x (R y z u)) :=
  (Eq.trans (e5560 x y z u) (e5563 y x z u))
theorem e5565 [Identities X] (x y z u w v5 : X) : ((K (x*(R y z u)) y)*(K y (T x (R y w v5)))) = (a y (T x (R y w v5)) (R y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (T x (R y w v5))))) (e5549 x y w v5 (R y z u)))) (e5564 (T x (R y w v5)) y z u))
theorem e5566 [Identities X] (x y z u w v5 : X) : (a x (T y (R x z u)) (R x w v5)) = ((K (y*(R x w v5)) x)*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (y*(R x w v5)) x)*j)) (e5546 x y z u))) (e5565 y x w v5 z u)))
theorem e5567 [Identities X] (x y z u w v5 : X) : (a x (T y (R x z u)) (R x w v5)) = (a x y (R x w v5)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5566 x y z u w v5))) (e5564 y x w v5))
theorem e5568 [Identities X] (x y z u : X) : (a x (T y x) (R x z u)) = (a x y (R x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (T y j) (R x z u))) (e5371 x (1:X)))) (e5567 x y (1:X) (1:X) z u))
theorem e5569 [Identities X] (x y : X) : (s (T x y) (s (T x y) y)) = (y*(K (b y x) y)) :=
  (Eq.trans (e2236 (T x y) y) (congrArg (fun j : X => (y*j)) (e3835 y x)))
theorem e5570 [Identities X] (x y z : X) : (T (s x (s x y)) (T z y)) = (T (s x (s x y)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s x (s x y)) (T z j))) (e126 x y))) (e4921 (s x (s x y)) z (s x y)))
theorem e5571 [Identities X] (x y z : X) : (T (T (s x (s x y)) x) z) = (L (T y z) (b y x) y) :=
  (Eq.symm (Eq.trans (e41 y z (b y x) y) (congrArg (fun j : X => (T j z)) (Eq.symm (e2256 x y)))))
theorem e5572 [Identities X] (x y z : X) : (T (T (s (T x y) (s (T x y) y)) x) z) = (L (T y z) (b y (T x y)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e5570 (T x y) y x))) (e5571 (T x y) y z))
theorem e5573 [Identities X] (x y z : X) : (T (T (x*(K (b x y) x)) y) z) = (L (T x z) (b x (T y x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T j y) z)) (e5569 y x))) (e5572 y x z))
theorem e5574 [Identities X] (x y z : X) : (L (T x y) (b x (T z x)) x) = (T (L x (b x z) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e4115 x z))) (e5573 x z y)))
theorem e5575 [Identities X] (x y z : X) : (L (T x y) (b x (T z x)) x) = (L (T x y) (b x z) x) :=
  (Eq.symm (Eq.trans (e41 x y (b x z) x) (Eq.symm (e5574 x y z))))
theorem e5576 [Identities X] (x y z u w : X) : (L (R (T x y) z u) (b x (T w x)) x) = (R (L (T x y) (b x w) x) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e5575 x y w))) (e168 (T x y) (b x (T w x)) x z u)))
theorem e5577 [Identities X] (x y z u w : X) : (L (R (T x y) z u) (b x (T w x)) x) = (L (R (T x y) z u) (b x w) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e5576 x y z u w))) (e168 (T x y) (b x w) x z u))
theorem e5578 [Identities X] (x y z u w : X) : ((K x y)*(R x z (R x u w))) = (T (R x z (R x u w)) y) :=
  (Eq.symm (Eq.trans (e2563 (R x z (R x u w)) y) (congrArg (fun j : X => (j*(R x z (R x u w)))) (e3992 x z u w y))))
theorem e5579 [Identities X] (x y z u w : X) : ((K x y)*(R x z (R x u w))) = (R (T x y) z (R x u w)) :=
  (Eq.symm (Eq.trans (e55 x y z (R x u w)) (Eq.symm (e5578 x y z u w))))
theorem e5580 [Identities X] (x y z u w : X) : ((K x y)*(b x (R x z (R x u w)))) = (b x (R (T x y) z (R x u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e5579 x y z u w))) (e5228 x y (R x z (R x u w)))))
theorem e5581 [Identities X] (x y z u w : X) : (b x (R (T x y) z (R x u w))) = ((K x y)*(a x z (R x u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e5563 x z u w))) (e5580 x y z u w)))
theorem e5582 [Identities X] (x y z u w : X) : (x*(R (T (T y x) z) u w)) = ((R (T y z) u w)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(R j u w))) (e63 y z x))) (e56 x (T y z) u w))
theorem e5583 [Identities X] (x y z u w : X) : ((R (T x y) z u)*(K w x)) = ((K w x)*(R (T x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K w x)*(R (T j y) z u))) (e1070 x w))) (e5582 (K w x) x y z u)))
theorem e5584 [Identities X] (x y z u w v5 : X) : (((R (T x y) z u)*(K w x))*v5) = (((K w x)*(R (T x y) z u))*v5) :=
  (e20 ((R (T x y) z u)*(K w x)) ((K w x)*(R (T x y) z u)) v5 (e5583 x y z u w))
theorem e5585 (x y : X) : (x*y) = x → (1:X) = y :=
  fun h1 => (e24 x (1:X) y (Eq.trans (e11 x) (Eq.symm h1)))
theorem e5586 [Identities X] (x y z u w v5 : X) : (((K x y)*(R (T y z) u w))*v5) = ((R (T y z) u w)*(K x y)) → (1:X) = v5 :=
  fun h1 => (e5585 ((R (T y z) u w)*(K x y)) v5 (Eq.trans (e5584 y z u w x v5) h1))
theorem e5587 [Identities X] (x y z u w : X) : (K x (K y (R (T x z) u w))) = (1:X) :=
  (Eq.symm (e5586 y x z u w (K x (K y (R (T x z) u w))) (e5219 y x (R (T x z) u w))))
theorem e5588 [Identities X] (x y z u : X) : (K x (K y (R x z u))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (R j z u)))) (e14 x))) (e5587 x y x z u))
theorem e5589 [Identities X] (x y z u : X) : (T x (K y (R x z u))) = x :=
  (e627 x (K y (R x z u)) (e5588 x y z u))
theorem e5590 [Identities X] (x y z u w : X) : (T (T x y) (K z (R x u w))) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e5589 x z u w))) (e63 x (K z (R x u w)) y)))
theorem e5591 [Identities X] (x y z u w v5 : X) : (K ((K (R x y z) u)*w) (T x v5)) = (K w (T x v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*w) (T x v5))) (e4410 x v5 y z u))) (e5548 (T x v5) y z (T u v5) w))
theorem e5592 [Identities X] (x y z : X) : ((x*(T y z))*(K z y)) = (x*y) :=
  (e16 (x*y) (T y z) ((x*(T y z))*y) ((x*(T y z))*(K z y)) (Eq.symm (e393 x y z)) (e2473 (x*(T y z)) z y))
theorem e5593 [Identities X] (x y z : X) : ((K x y)*(z*(K y x))) = (T z (K x y)) :=
  (Eq.trans (e3615 x y z) (e2623 z y x))
theorem e5594 [Identities X] (x y z : X) : (T (x*(T y z)) (K y z)) = ((K y z)*(x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K y z)*j)) (e5592 x y z))) (e5593 y z (x*(T y z)))))
theorem e5595 [Identities X] (x y z u : X) : (K (x*(T y z)) (T u (K y z))) = (K ((K y z)*(x*y)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e5594 x y z))) (e2562 (x*(T y z)) (K y z) u)))
theorem e5596 [Identities X] (x y z u w v5 : X) : (K (x*(T (R y z u) w)) (T (T y v5) (K (R y z u) w))) = (K (x*(R y z u)) (T y v5)) :=
  (Eq.trans (e5595 x (R y z u) w (T y v5)) (e5591 y z u w (x*(R y z u)) v5))
theorem e5597 [Identities X] (x y z u w v5 : X) : (K (x*(R (T y z) u w)) (T (T y v5) (K (R y u w) z))) = (K (x*(R y u w)) (T y v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) (T (T y v5) (K (R y u w) z)))) (Eq.symm (e55 y z u w)))) (e5596 x y u w z v5))
theorem e5598 [Identities X] (x y z u w v5 : X) : (K (x*(R (T y z) u w)) (T (T y v5) (K z (R y u w)))) = (K (x*(R y u w)) (T y v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*(R (T y z) u w)) j)) (e2623 (T y v5) (R y u w) z))) (e5597 x y z u w v5))
theorem e5599 [Identities X] (x y z u w v5 : X) : (K (x*(R (T y z) u w)) (T y v5)) = (K (x*(R y u w)) (T y v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*(R (T y z) u w)) j)) (e5590 y v5 z u w))) (e5598 x y z u w v5))
theorem e5600 [Identities X] (x y z u w : X) : (T ((T x y)*(K (z*(R x u w)) (T x y))) z) = (R (T x y) z (R (T x y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((T x y)*j) z)) (e5599 z x y u w y))) (e5554 (T x y) z u w))
theorem e5601 [Identities X] (x y z u w : X) : (T (T (x*(K (y*(R x z u)) x)) w) y) = (R (T x w) y (R (T x w) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e3583 x w (y*(R x z u))))) (e5600 x w y z u))
theorem e5602 [Identities X] (x y z u : X) : (T (T (s (x*y) (z*y)) u) z) = (R (T (b z x) u) z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T j u) z)) (e49 x z y))) (e1181 x z z y u))
theorem e5603 [Identities X] (x y z u w : X) : (T (T (x*(K (y*(R x z u)) x)) w) y) = (R (T (b y (y*x)) w) y (R x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T j w) y)) (e5553 y x z u))) (e5602 (y*x) (R x z u) y w))
theorem e5604 [Identities X] (x y z u w : X) : (T (T (x*(K (y*(R x z u)) x)) w) y) = (R (T x w) y (R x z u)) :=
  (Eq.trans (e5603 x y z u w) (congrArg (fun j : X => (R (T j w) y (R x z u))) (e9 y x)))
theorem e5605 [Identities X] (x y z u w : X) : (R (T x y) z (R (T x y) u w)) = (R (T x y) z (R x u w)) :=
  (Eq.trans (Eq.symm (e5601 x z u w y)) (e5604 x z u w y))
theorem e5606 [Identities X] (x y z u w : X) : ((R x y z)*u) = ((K w x)*(R x y z)) → (K w x) = u :=
  fun h1 => (e24 (R x y z) (K w x) u (Eq.trans (e4990 x y z w) (Eq.symm h1)))
theorem e5607 [Identities X] (x y : X) : ((b x y)*(b (s y x) (1:X))) = (b (s y x) (b x y)) :=
  (e2 (s y x) (b (s y x) (b x y)) ((b x y)*((s y x)*(b (s y x) (1:X)))) ((b x y)*(b (s y x) (1:X))) (e36 (s y x) (b x y) (s y x)) (e1981 y x (b (s y x) (1:X))))
theorem e5608 [Identities X] (x y z : X) : (b (s x y) (b y x)) = ((b y x)*z) → (b (s x y) (1:X)) = z :=
  fun h1 => (e24 (b y x) (b (s x y) (1:X)) z (Eq.trans (e5607 y x) h1))
theorem e5609 [Identities X] (x y z u : X) : ((K x y)*(b (R x z u) (1:X))) = (b (R x z u) (K x y)) :=
  (e2 (R x z u) (b (R x z u) (K x y)) ((K x y)*((R x z u)*(b (R x z u) (1:X)))) ((K x y)*(b (R x z u) (1:X))) (e36 (R x z u) (K x y) (R x z u)) (e5446 x z u y (b (R x z u) (1:X))))
theorem e5610 [Identities X] (x y z u : X) : (b (R (x*(K y x)) z u) (R x z u)) = (K (R x z u) y) :=
  (Eq.symm (Eq.trans (e2385 (R x z u) y) (congrArg (fun j : X => (b j (R x z u))) (Eq.symm (e4987 x y z u)))))
theorem e5611 [Identities X] (x y z u w : X) : (K (R x y z) (u*(K x w))) = (b (R (x*(K u x)) y z) (R x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (x*j) y z) (R x y z))) (e2965 u x w))) (e5610 x (u*(K x w)) y z)))
theorem e5612 [Identities X] (x y z u w : X) : (K (R x y z) (u*(K x w))) = (K (R x y z) u) :=
  (Eq.trans (Eq.symm (Eq.symm (e5611 x y z u w))) (e5610 x u y z))
theorem e5613 [Identities X] (x y : X) : (s (x*(K (b y (1:X)) y)) x) = (K (b y (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(K (b y (1:X)) y)) j)) (e578 x y))) (e450 x (K (b y (1:X)) y)))
theorem e5614 [Identities X] (x y z : X) : (K (b x (s x (s (y*z) y))) x) = (s (y*(z*(T (b z (1:X)) x))) y) :=
  (Eq.trans (e757 x (y*z) y) (congrArg (fun j : X => (s j y)) (e251 y z x)))
theorem e5615 [Identities X] (x y : X) : (K (b x (s x (s (y*x) y))) x) = (s (y*((b x (1:X))*x)) y) :=
  (Eq.trans (e5614 x y x) (congrArg (fun j : X => (s (y*j) y)) (e23 x (b x (1:X)))))
theorem e5616 [Identities X] (x y : X) : (K (b x (s x (s (y*x) y))) x) = (s (y*(K (b x (1:X)) x)) y) :=
  (Eq.trans (e5615 x y) (congrArg (fun j : X => (s (y*j) y)) (Eq.symm (e27 x))))
theorem e5617 [Identities X] (x y : X) : (b (s (x*y) x) (s (x*(K (b y (1:X)) y)) x)) = (T (b (s (x*y) x) (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*y) x) j)) (e5616 y x))) (e1172 (s (x*y) x) y))
theorem e5618 [Identities X] (x y : X) : (b (s (x*y) x) (K (b y (1:X)) y)) = (T (b (s (x*y) x) (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*y) x) j)) (e5613 x y))) (e5617 x y))
theorem e5619 [Identities X] (x y : X) : (T ((s (x*y) x)*(b (s (x*y) x) (K (b y (1:X)) y))) (b (s (x*y) x) y)) = (K (b y (b (s (x*y) x) y)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((s (x*y) x)*j) (b (s (x*y) x) y))) (Eq.symm (e5618 x y)))) (e3423 (s (x*y) x) y))
theorem e5620 [Identities X] (x y : X) : (T (K (b x (1:X)) x) (b (s (y*x) y) x)) = (K (b x (b (s (y*x) y) x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (s (y*x) y) x))) (e3 (s (y*x) y) (K (b x (1:X)) x)))) (e5619 y x))
theorem e5621 [Identities X] (x y : X) : (K (b x (b (s (y*x) y) x)) x) = (K (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (e5620 x y)) (e1113 x (b (s (y*x) y) x)))
theorem e5622 [Identities X] (x y : X) : (K (b x (K x y)) x) = (K (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x j) x)) (Eq.symm (e2385 x y)))) (e5621 x y))
theorem e5623 [Identities X] (x y : X) : ((K x y)*(K (b x (1:X)) x)) = ((b x (K x y))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e5622 x y))) (e7 (K x y) x))
theorem e5624 [Identities X] (x y : X) : (K x y) = ((s (1:X) x)*(T x y)) :=
  (Eq.symm (Eq.trans (e1753 x y) (Eq.symm (e2348 x y))))
theorem e5625 [Identities X] (x y : X) : ((K x y)*(K (b x (1:X)) x)) = ((b x (1:X))*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b x (1:X)) x))) (Eq.symm (e5624 x y)))) (e1818 x (T x y)))
theorem e5626 [Identities X] (x y : X) : ((b x (K x y))*x) = ((b x (1:X))*(T x y)) :=
  (Eq.trans (Eq.symm (e5623 x y)) (e5625 x y))
theorem e5627 [Identities X] (x y : X) : ((b x (K x y))*(K y x)) = (b x (1:X)) :=
  (e16 (b x (1:X)) (T x y) ((b x (K x y))*x) ((b x (K x y))*(K y x)) (Eq.symm (e5626 x y)) (e2473 (b x (K x y)) y x))
theorem e5628 [Identities X] (x y z : X) : (R (s x (b y (K y z))) (b y (K y z)) (K z y)) = (s (x*(K z y)) (b y (1:X))) :=
  (Eq.trans (e49 x (b y (K y z)) (K z y)) (congrArg (fun j : X => (s (x*(K z y)) j)) (e5627 y z)))
theorem e5629 [Identities X] (x y z : X) : (s (x*(K y z)) (b z (1:X))) = (s x (b z (K z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4651 (s x (b z (K z y))) z y y)) (e5628 x z y)))
theorem e5630 [Identities X] (x y : X) : (s (T x y) (b y (1:X))) = (s x (b y (K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y (1:X)))) (Eq.symm (e2349 x y)))) (e5629 x x y))
theorem e5631 [Identities X] (x y : X) : (b (s (T x y) (b y (1:X))) x) = (b y (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (Eq.symm (e5630 x y)))) (e97 x (b y (K y x))))
theorem e5632 [Identities X] (x y : X) : (b (s (T (s x y) y) (b y (1:X))) (s x y)) = (b y (K y (b y x))) :=
  (Eq.trans (e5631 (s x y) y) (congrArg (fun j : X => (b y j)) (e3189 y x)))
theorem e5633 [Identities X] (x y : X) : (b (s (b x y) (b x (1:X))) (s y x)) = (b x (K x (b x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s j (b x (1:X))) (s y x))) (e43 y x))) (e5632 y x))
theorem e5634 [Identities X] (x y z : X) : (T (x*(s y x)) (s z y)) = (x*(s (T y (b y z)) x)) :=
  (Eq.trans (e2136 x y (s z y)) (congrArg (fun j : X => (x*(s j x))) (e2238 y z)))
theorem e5635 [Identities X] (x y z : X) : (T (x*(s y x)) (s z y)) = (T (x*(s y x)) (b y z)) :=
  (Eq.symm (Eq.trans (e2136 x y (b y z)) (Eq.symm (e5634 x y z))))
theorem e5636 [Identities X] (x y z : X) : (T (x*(s y x)) (b (s y z) (1:X))) = (T (x*(s y x)) (b y z)) :=
  (Eq.trans (e1752 (x*(s y x)) y z) (e5635 x y z))
theorem e5637 [Identities X] (x y z : X) : (T (T x y) (b x z)) = (T (b (b x z) z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e145 x z))) (e63 x (b x z) y)))
theorem e5638 [Identities X] (x y z u : X) : ((b x y)*(T (b (b x y) y) z)) = (u*(b x y)) → (T x z) = u :=
  fun h1 => (Eq.symm (e447 (b x y) (T x z) u (Eq.trans (congrArg (fun j : X => ((b x y)*j)) (e5637 x z y)) h1)))
theorem e5639 [Identities X] (x y : X) : (T (x*y) (b y (1:X))) = (b (b (x*y) x) x) :=
  (e5638 (x*y) x (b y (1:X)) (b (b (x*y) x) x) (e2626 x y (b (b (x*y) x) x)))
theorem e5640 [Identities X] (x y : X) : (b (L (b x (1:X)) x y) y) = (T (y*x) (b x (1:X))) :=
  (Eq.symm (Eq.trans (e5639 y x) (congrArg (fun j : X => (b j y)) (Eq.symm (e38 x y)))))
theorem e5641 [Identities X] (x y : X) : (s x (T (x*y) (b y (1:X)))) = (L (b y (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e5640 y x))) (e165 x (L (b y (1:X)) y x)))
theorem e5642 [Identities X] (x y : X) : (s x (T (x*(s y x)) (b y x))) = (L (b (s y x) (1:X)) (s y x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e5636 x y x))) (e5641 x (s y x)))
theorem e5643 [Identities X] (x y : X) : (L (b (s (s x y) x) (1:X)) (s (s x y) x) x) = (s x (T (x*(s (s x y) x)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (T (x*(s (s x y) x)) j))) (e97 x y))) (e5642 x (s x y))))
theorem e5644 [Identities X] (x y : X) : (L (b (s (s x y) x) (1:X)) (s (s x y) x) x) = (s x (b y (T x (b y (1:X))))) :=
  (Eq.trans (e5643 x y) (congrArg (fun j : X => (s x j)) (e2163 x y)))
theorem e5645 [Identities X] (x y : X) : (L (b (s (s x y) x) (1:X)) (s (s x y) x) x) = (b (s (T x (b y (1:X))) y) x) :=
  (Eq.trans (e38 (s (s x y) x) x) (congrArg (fun j : X => (b j x)) (Eq.symm (e2629 x y))))
theorem e5646 [Identities X] (x y : X) : (s x (b y (T x (b y (1:X))))) = (b (s (T x (b y (1:X))) y) x) :=
  (Eq.trans (Eq.symm (e5644 x y)) (e5645 x y))
theorem e5647 [Identities X] (x y : X) : (b (s (T x (b (b y (1:X)) (1:X))) (b y (1:X))) x) = (s x (b (b y (1:X)) (T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (b (b y (1:X)) j))) (e1479 x y))) (e5646 x (b y (1:X)))))
theorem e5648 [Identities X] (x y : X) : (s x (b (b y (1:X)) (T x y))) = (b (s (T x y) (b y (1:X))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s j (b y (1:X))) x)) (e1479 x y))) (e5647 x y)))
theorem e5649 [Identities X] (x y : X) : (b (b (s (T x y) (b y (1:X))) x) x) = (b (b y (1:X)) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e5648 x y))) (e97 x (b (b y (1:X)) (T x y))))
theorem e5650 [Identities X] (x y : X) : (b (b (s (b x y) (b x (1:X))) (s y x)) (s y x)) = (b (b x (1:X)) (T (s y x) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (s j (b x (1:X))) (s y x)) (s y x))) (e43 y x))) (e5649 (s y x) x))
theorem e5651 [Identities X] (x y : X) : (b (b (s (b x y) (b x (1:X))) (s y x)) (s y x)) = (b (b x (1:X)) (b x y)) :=
  (Eq.trans (e5650 x y) (congrArg (fun j : X => (b (b x (1:X)) j)) (e43 y x)))
theorem e5652 [Identities X] (x y : X) : (b (b x (K x (b x y))) (s y x)) = (b (b x (1:X)) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s y x))) (e5633 x y))) (e5651 x y))
theorem e5653 [Identities X] (x y : X) : (b (b x (K x ((b x (1:X))*y))) (s y x)) = (b (b x (1:X)) (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x j) (s y x))) (Eq.symm (e4323 x y)))) (e5652 x y))
theorem e5654 [Identities X] (x y z u : X) : (b (b (R x y z) (K (R x y z) (b (R x y z) (1:X)))) (s (K x u) (R x y z))) = (b (b (R x y z) (1:X)) (b (R x y z) (K x u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (R x y z) j) (s (K x u) (R x y z)))) (e5612 x y z (b (R x y z) (1:X)) u))) (e5653 (R x y z) (K x u)))
theorem e5655 [Identities X] (x y z u : X) : (b (s (1:X) (R x y z)) (s (K x u) (R x y z))) = (b (b (R x y z) (1:X)) (b (R x y z) (K x u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s (K x u) (R x y z)))) (e1013 (R x y z)))) (e5654 x y z u))
theorem e5656 [Identities X] (x y z u w : X) : (R (R x y z) u (K x w)) = (R x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e2464 x u w))) (e547 x u (K x w) y z)))
theorem e5657 [Identities X] (x y z u : X) : ((b (R x y z) (1:X))*(K x u)) = (b (R x y z) (K x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K x u))) (e5656 x y z (b (R x y z) (1:X)) u))) (e414 (R x y z) (K x u))))
theorem e5658 [Identities X] (x y z u : X) : (b (b (R x y z) (1:X)) (b (R x y z) (K x u))) = (K x u) :=
  (e117 (b (R x y z) (1:X)) (K x u) (b (R x y z) (K x u)) (e5657 x y z u))
theorem e5659 [Identities X] (x y z u : X) : (b (s (1:X) (R x y z)) (s (K x u) (R x y z))) = (K x u) :=
  (Eq.trans (Eq.symm (Eq.symm (e5655 x y z u))) (e5658 x y z u))
theorem e5660 [Identities X] (x y z u : X) : ((s (1:X) (R x y z))*(K x u)) = (s (K x u) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (R x y z))*j)) (e5659 x y z u))) (e3 (s (1:X) (R x y z)) (s (K x u) (R x y z))))
theorem e5661 [Identities X] (x y z u w : X) : ((x*(K y z))*(R z u w)) = (x*((K y z)*(R z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*(R j u w))) (e2471 z y x))) (e284 x (K y z) z u w))
theorem e5662 [Identities X] (x y z u w : X) : (R x (K y z) (R z u w)) = x :=
  (e830 x (K y z) (R z u w) x (e5661 x y z u w))
theorem e5663 [Identities X] (x y z u w : X) : (s x ((K y z)*(R z u w))) = ((s x (R z u w))*(K z y)) :=
  (Eq.trans (Eq.symm (e5286 x (R z u w) z y)) (e5662 ((s x (R z u w))*(K z y)) y z u w))
theorem e5664 [Identities X] (x y z u : X) : (b (s (1:X) (b (K x y) (R x z u))) ((K x y)*(b (R x z u) (1:X)))) = ((b (R x z u) (K x y))*(b (K x y) (R x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) (b (K x y) (R x z u))) j)) (Eq.symm (e5609 x y z u)))) (e592 (K x y) (R x z u)))
theorem e5665 [Identities X] (x y z u : X) : (b (s (1:X) ((K x y)*(R y z u))) ((K y x)*(b (R y z u) (1:X)))) = ((b (R y z u) (K y x))*(b (K y x) (R y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) j) ((K y x)*(b (R y z u) (1:X))))) (e2524 y x (R y z u)))) (e5664 y x z u))
theorem e5666 [Identities X] (x y z u : X) : (b ((s (1:X) (R x y z))*(K x u)) ((K x u)*(b (R x y z) (1:X)))) = ((b (R x y z) (K x u))*(b (K x u) (R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K x u)*(b (R x y z) (1:X))))) (e5663 (1:X) u x y z))) (e5665 u x y z))
theorem e5667 [Identities X] (x y z u : X) : (b (s (K x y) (R x z u)) ((K x y)*(b (R x z u) (1:X)))) = ((b (R x z u) (K x y))*(b (K x y) (R x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K x y)*(b (R x z u) (1:X))))) (e5660 x z u y))) (e5666 x z u y))
theorem e5668 [Identities X] (x y z u : X) : (b (s (K x y) (R x z u)) (b (R x z u) (K x y))) = ((b (R x z u) (K x y))*(b (K x y) (R x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (K x y) (R x z u)) j)) (e5609 x y z u))) (e5667 x y z u))
theorem e5669 [Identities X] (x y z u : X) : (b (s (K x y) (R x z u)) (1:X)) = (b (K x y) (R x z u)) :=
  (e5608 (K x y) (R x z u) (b (K x y) (R x z u)) (e5668 x y z u))
theorem e5670 [Identities X] (x y z u : X) : (b (s (K x y) (R x z u)) (1:X)) = ((K y x)*(R x z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e5669 x y z u))) (e2524 x y (R x z u)))
theorem e5671 [Identities X] (x y : X) : (b (s (K x y) x) (1:X)) = (x*(K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e3649 x y))) (e97 (1:X) (x*(K y x))))
theorem e5672 [Identities X] (x y z u w : X) : ((R x y (R x z u))*(K w (R x y (R x z u)))) = (b (s (K x w) (R x y (R x z u))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s j (R x y (R x z u))) (1:X))) (e3992 x y z u w))) (e5671 (R x y (R x z u)) w)))
theorem e5673 [Identities X] (x y z u w : X) : ((R x y (R x z u))*(K w (R x y (R x z u)))) = ((K w x)*(R x y (R x z u))) :=
  (Eq.trans (e5672 x y z u w) (e5670 x w y (R x z u)))
theorem e5674 [Identities X] (x y z u w : X) : (K x (R y z (R y u w))) = (K x y) :=
  (Eq.symm (e5606 y z (R y u w) (K x (R y z (R y u w))) x (e5673 y z u w x)))
theorem e5675 [Identities X] (x y z u w v5 : X) : (K (T x y) (T z y)) = (K x (R z u (R (T z y) w v5))) :=
  (Eq.trans (Eq.symm (e5674 (T x y) (T z y) u w v5)) (e5222 x y z u (R (T z y) w v5)))
theorem e5676 [Identities X] (x y z u w v5 : X) : (K x (R y z (R (T y u) w v5))) = (K x y) :=
  (Eq.trans (Eq.symm (e5675 x u y z w v5)) (e2600 x u y))
theorem e5677 [Identities X] (x y z u w v5 : X) : ((K x y)*(b y (R (T y x) z (R (T y u) w v5)))) = (b y (R y z (R (T y u) w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y (R (T y x) z (R (T y u) w v5))))) (e5676 x y z u w v5))) (e4798 x y z (R (T y u) w v5)))

end AimBound.Cert
