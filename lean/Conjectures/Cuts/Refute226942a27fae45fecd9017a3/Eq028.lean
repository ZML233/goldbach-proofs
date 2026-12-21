import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq027

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:7800. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e15872 [Identities X] (x y z u w : X) : (K x (T y ((T z u)*w))) = (K x (T y (z*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e12613 z u w))) (e10960 x y ((T z u)*w) u (T z w))))
theorem e15873 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (L x y (K z u)) w) = (K x w) :=
  (e15863 x w y (K z u) (K x w) (e13460 x w y z u))
theorem e15874 [Identities X] (x y z u w : X) : ((K (L x y (K z (T u ((T x w)*y)))) w)*((x*y)*(K z (T u ((T x w)*y))))) = ((K z u)*((T x w)*y)) :=
  (Eq.symm (e12439 ((K z u)*((T x w)*y)) (((T x w)*y)*(K z (T u ((T x w)*y)))) ((K (L x y (K z (T u ((T x w)*y)))) w)*((x*y)*(K z (T u ((T x w)*y))))) (Eq.symm (e2557 ((T x w)*y) z u)) (e12032 x y (K z (T u ((T x w)*y))) w)))
theorem e15875 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x y)*((x*z)*(K u (T w ((T x y)*z))))) = ((K u w)*((T x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((x*z)*(K u (T w ((T x y)*z)))))) (e15873 x z u (T w ((T x y)*z)) y))) (e15874 x z u w y))
theorem e15876 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x y)*((x*z)*(K u (T w (x*z))))) = ((K u w)*((T x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*((x*z)*j))) (e15872 u w x y z))) (e15875 x y z u w))
theorem e15877 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x y)*((K z u)*(x*w))) = ((K z u)*((T x y)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2557 (x*w) z u))) (e15876 x y w z u))
theorem e15878 [Identities X] (x y z u w : X) : (b ((K x y)*(T z u)) ((K z u)*((K x y)*(z*w)))) = (L (L w z (K x y)) ((K x y)*z) (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K z u)*((K x y)*(z*w))))) (e15868 z u x y))) (e1800 (K z u) (K x y) z w))
theorem e15879 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (L x y (K z u)) ((K z u)*y) (K y w)) = (b ((K z u)*(T y w)) ((K z u)*((T y w)*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((K z u)*(T y w)) j)) (e15877 y w z u x))) (e15878 z u y w x)))
theorem e15880 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (L x y (K z u)) ((K z u)*y) (K y w)) = (L x (T y w) (K z u)) :=
  (Eq.symm (e12439 (L x (T y w) (K z u)) (b ((K z u)*(T y w)) ((K z u)*((T y w)*x))) (L (L x y (K z u)) ((K z u)*y) (K y w)) (e30 x (T y w) (K z u)) (e15879 x y z u w)))
theorem e15881 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (T y z) (K u w)) = (L x y (K u w)) :=
  (Eq.symm (e15871 (L x y (K u w)) u w y z (L x (T y z) (K u w)) (e15880 x y u w z)))
theorem e15882 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (T y z) (K (b y (1:X)) u)) = x :=
  (Eq.symm (e12439 x (L x y (K (b y (1:X)) u)) (L x (T y z) (K (b y (1:X)) u)) (Eq.symm (e12491 x y u)) (e15881 x y z (b y (1:X)) u)))
theorem e15883 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (T (b y z) u) (K (b z y) w)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (T (b y z) u) j)) (e2504 y z w))) (e15882 x (b y z) u w))
theorem e15884 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (T (b (y*z) z) u) (K (T y z) w)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (T (b (y*z) z) u) (K j w))) (Eq.symm (e13 y z)))) (e15883 x (y*z) z u w))
theorem e15885 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (T (b (y*z) z) u) (K y w)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (T (b (y*z) z) u) j)) (e2600 y z w))) (e15884 x y z u (T w z)))
theorem e15886 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b (y*z) z) (K y u)) = x :=
  (e12851 x (b (y*z) z) (K y u) x (e15885 x y z (K y u) u))
theorem e15887 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b (y*z) z) (K u (b y (1:X)))) = x :=
  (e12526 (L x (b (y*z) z) (K u (b y (1:X)))) (L x (b (y*z) z) (K y u)) x (e15858 x (b (y*z) z) u y) (e15886 x y z u))
theorem e15888 [Identities X] (x y z : X) : ((s x (y*x))*(L z (b (y*x) x) (K (y*x) (b y (1:X))))) = ((K (y*x) (b y (1:X)))*((b (y*x) x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L z (b (y*x) x) (K (y*x) (b y (1:X)))))) (e11309 y x))) (e37 (K (y*x) (b y (1:X))) (b (y*x) x) z))
theorem e15889 [Identities X] [FlexibleAll X] (x y z : X) : ((K (x*y) (b x (1:X)))*((b (x*y) y)*z)) = ((s y (x*y))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s y (x*y))*j)) (e15887 z x y (x*y)))) (e15888 y x z)))
theorem e15890 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (y*(K z u)) w)) = (K x (b y ((K u z)*w))) :=
  (Eq.symm (e12439 (K x (b y ((K u z)*w))) (K x ((K u z)*(b y w))) (K x (b (y*(K z u)) w)) (e14216 x y u z w) (e13468 x y z u w)))
theorem e15891 [Identities X] (x y z u : X) : (K x (L (b y z) z u)) = (K x (b (u*y) (u*z))) :=
  (Eq.symm (e12526 (K x (b (u*y) (u*z))) (L (K x (b y z)) z u) (K x (L (b y z) z u)) (Eq.symm (e2487 x y z u)) (e3793 x (b y z) z u)))
theorem e15892 [Identities X] (x y z u : X) : (K x (L (b (y*z) u) u (b (y*z) z))) = (K x (b (z*(K (b y (1:X)) (y*z))) ((b (y*z) z)*u))) :=
  (Eq.trans (e15891 x (y*z) u (b (y*z) z)) (congrArg (fun j : X => (K x (b j ((b (y*z) z)*u)))) (e10356 y z)))
theorem e15893 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x y)*(a x z (K u y))) = w → (K x (L y z u)) = w :=
  fun h1 => (e13457 x z u y w (Eq.trans (e13394 x z u y (K x y)) h1))
theorem e15894 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((K x y)*(a x z (K y (b u w)))) = v5 → (K x (L y z (b w u))) = v5 :=
  fun h1 => (e15893 x y z (b w u) v5 (Eq.trans (congrArg (fun j : X => ((K x y)*(a x z j))) (e12525 w u y)) h1))
theorem e15895 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z (b (b u w) (1:X)))) = v5 → (K x (L y z (b w u))) = v5 :=
  fun h1 => (e15894 x y z u w v5 (Eq.trans (e15240 x y z (b u w)) h1))
theorem e15896 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z (b (b (b u w) w) v5))) = (K x (L y z (b u v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y z (b j v5)))) (e145 u w))) (e14617 x y z u (b u w) v5))
theorem e15897 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (b u (b w u)))) = (K x (L y z (b w (1:X)))) :=
  (e15895 x y z (b w u) u (K x (L y z (b w (1:X)))) (e15896 x y z w u (1:X)))
theorem e15898 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (b (u*w) w))) = (K x (L y z (b u (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y z (b (u*w) j)))) (e9 u w))) (e15897 x y z (u*w) u))
theorem e15899 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b (y*z) u) u (b y (1:X)))) = (K x (b (z*(K (b y (1:X)) (y*z))) ((b (y*z) z)*u))) :=
  (Eq.symm (e12526 (K x (b (z*(K (b y (1:X)) (y*z))) ((b (y*z) z)*u))) (K x (L (b (y*z) u) u (b (y*z) z))) (K x (L (b (y*z) u) u (b y (1:X)))) (Eq.symm (e15892 x y z u)) (e15898 x (b (y*z) u) u y z)))
theorem e15900 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b (y*z) u) u (b y (1:X)))) = (K x (b z ((K (y*z) (b y (1:X)))*((b (y*z) z)*u)))) :=
  (Eq.symm (e12439 (K x (b z ((K (y*z) (b y (1:X)))*((b (y*z) z)*u)))) (K x (b (z*(K (b y (1:X)) (y*z))) ((b (y*z) z)*u))) (K x (L (b (y*z) u) u (b y (1:X)))) (Eq.symm (e15890 x z (b y (1:X)) (y*z) ((b (y*z) z)*u))) (e15899 x y z u)))
theorem e15901 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b (y*z) u) u (b y (1:X)))) = (K x (b z ((s z (y*z))*u))) :=
  (Eq.trans (e15900 x y z u) (congrArg (fun j : X => (K x (b z j))) (e15889 y z u)))
theorem e15902 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b (y*z) u) z (b y (1:X)))) = (K x (b z (b y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2220 z y u z (b y (1:X))))) (e14491 x (b z (b y u)) z y))
theorem e15903 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y (z*u) (b z (1:X)))) = (K x (L y u (b z (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y j (b z (1:X))))) (e9 z u))) (e15277 x y z (z*u))))
theorem e15904 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b (y*z) u) u (b y (1:X)))) = (K x (L (b (y*z) u) z (b y (1:X)))) :=
  (e13453 x (y*z) u (b y (1:X)) (K x (L (b (y*z) u) z (b y (1:X)))) (e15903 x (b (y*z) u) y z))
theorem e15905 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b (y*z) u) u (b y (1:X)))) = (K x (b z (b y u))) :=
  (Eq.symm (e12439 (K x (b z (b y u))) (K x (L (b (y*z) u) z (b y (1:X)))) (K x (L (b (y*z) u) u (b y (1:X)))) (Eq.symm (e15902 x y z u)) (e15904 x y z u)))
theorem e15906 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y ((s y (z*y))*u))) = (K x (b y (b z u))) :=
  (e12526 (K x (b y ((s y (z*y))*u))) (K x (L (b (z*y) u) u (b z (1:X)))) (K x (b y (b z u))) (Eq.symm (e15901 x z y u)) (e15905 x z y u))
theorem e15907 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y ((s y (T z y))*u))) = (K x (b y (b (b y z) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y ((s y j)*u)))) (Eq.symm (e12473 z y)))) (e15906 x y (b y z) u))
theorem e15908 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (b (b y z) u))) = (K x (b y ((b z y)*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (j*u)))) (e12756 y z))) (e15907 x y z u)))
theorem e15909 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x (K y (b z u)))*(K x (b y ((b z y)*u)))) = (K x (s (b (b y z) u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y (b z u)))*j)) (e15908 x y z u))) (e15840 x y z u))
theorem e15910 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (b (b y z) u) y)) = (K x (s ((b z y)*u) y)) :=
  (Eq.symm (e12526 (K x (s ((b z y)*u) y)) ((K x (K y (b z u)))*(K x (b y ((b z y)*u)))) (K x (s (b (b y z) u) y)) (Eq.symm (e15845 x y z u)) (e15909 x y z u)))
theorem e15911 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s ((b y z)*(T u (b (b z y) (1:X)))) z)) = (K x (s (s u (b z y)) z)) :=
  (Eq.symm (e15838 x (b z y) u z (K x (s ((b y z)*(T u (b (b z y) (1:X)))) z)) (e15910 x z y (T u (b (b z y) (1:X))))))
theorem e15912 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s ((b y z)*(T u (b y z))) z)) = (K x (s (s u (b z y)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s ((b y z)*j) z))) (e2628 u z y))) (e15911 x y z u))
theorem e15913 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (s y (b z u)) z)) = (K x (s (y*(b u z)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j z))) (e23 (b u z) y))) (e15912 x u z y)))
theorem e15914 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (s y (b z (z*u))) z)) = (K x (s (y*(L (b u (1:X)) u z)) z)) :=
  (Eq.trans (e15913 x y z (z*u)) (congrArg (fun j : X => (K x (s (y*j) z))) (Eq.symm (e38 u z))))
theorem e15915 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (y*(L (b z (1:X)) z u)) u)) = (K x (s (s y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (s y j) u))) (e9 u z))) (e15914 x y u z)))
theorem e15916 [Identities X] (x y z u : X) : (K x (L (s (s y z) u) (b z y) z)) = (K x (s y (u*z))) :=
  (Eq.symm (e12526 (K x (s y (u*z))) (R (K x (s (s y z) u)) (b z y) z) (K x (L (s (s y z) u) (b z y) z)) (Eq.symm (e6652 x y z u)) (e13479 x (s (s y z) u) (b z y) z)))
theorem e15917 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (s (s y z) u) y z)) = (K x (s y (u*z))) :=
  (e15251 x (s (s y z) u) z y (K x (s y (u*z))) (e15916 x y z u))
theorem e15918 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (s y z) u (b y u))) = (K x (s u (z*(b y u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (s j z) u (b y u)))) (e165 u y))) (e15917 x u (b y u) z))
theorem e15919 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (s (y*z) u) y (b z (1:X)))) = (K x (s y (u*(b (y*z) y)))) :=
  (Eq.symm (e12526 (K x (s y (u*(b (y*z) y)))) (K x (L (s (y*z) u) y (b (y*z) y))) (K x (L (s (y*z) u) y (b z (1:X)))) (Eq.symm (e15918 x (y*z) u y)) (e15250 x (s (y*z) u) y y z)))
theorem e15920 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y (z*(b (y*u) y)))) = (K x (s y (s z u))) :=
  (e12526 (K x (s y (z*(b (y*u) y)))) (K x (L (s (y*u) z) y (b u (1:X)))) (K x (s y (s z u))) (Eq.symm (e15919 x y u z)) (e15288 x y u z))
theorem e15921 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (s (T y z) z) u w)) = (K (L x u w) (b z y)) :=
  (Eq.symm (e12526 (K (L x u w) (b z y)) (K (L x u w) (s (T y z) z)) (K x (L (s (T y z) z) u w)) (Eq.symm (e13752 (L x u w) y z)) (e7216 x u w (s (T y z) z))))
theorem e15922 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (s (T y z) z) u w)) = (K x (L (b z y) u w)) :=
  (Eq.symm (e12439 (K x (L (b z y) u w)) (K (L x u w) (b z y)) (K x (L (s (T y z) z) u w)) (Eq.symm (e7216 x u w (b z y))) (e15921 x y z u w)))
theorem e15923 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (s y (T z y)) u w)) = (K x (L (b z y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L j u w))) (e2551 y z))) (e15922 x y z u w))
theorem e15924 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y ((T z u)*(b u y)))) = (K x (L (b z u) y (b u y))) :=
  (Eq.symm (e12526 (K x (L (b z u) y (b u y))) (K x (L (s u (T z u)) y (b u y))) (K x (s y ((T z u)*(b u y)))) (Eq.symm (e15923 x u z y (b u y))) (e15918 x u (T z u) y)))
theorem e15925 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z (b (T u w) v5))) = ((a x z (K (b u v5) y))*(K x y)) :=
  (Eq.symm (e12439 ((a x z (K (b u v5) y))*(K x y)) (K x (L y z (b u v5))) (K x (L y z (b (T u w) v5))) (e13695 x z (b u v5) y) (e14617 x y z u w v5)))
theorem e15926 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (L y z (b (T u w) v5))) = v6 → (K x (L y z (b u v5))) = v6 :=
  fun h1 => (e13457 x z (b u v5) y v6 (Eq.trans (Eq.symm (e15925 x y z u w v5)) h1))
theorem e15927 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (L y z (b (s u w) v5))) = v6 → (K x (L y z (b (b w u) v5))) = v6 :=
  fun h1 => (e15926 x y z (b w u) (b w (s u w)) v5 v6 (Eq.trans (congrArg (fun j : X => (K x (L y z (b j v5)))) (e12944 w u)) h1))
theorem e15928 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (R z u (b u (1:X))))) = (K x (b y (L z u (b u (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e15246 u z))) (e15271 x y u z))
theorem e15929 [Identities X] (x y : X) : ((b x (1:X))*(b (b (y*x) y) y)) = ((y*x)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e5639 y x))) (e23 (b x (1:X)) (y*x)))
theorem e15930 [Identities X] (x y : X) : ((b x (1:X))*(b (b (y*x) y) y)) = (R y x (b x (1:X))) :=
  (Eq.symm (e12439 (R y x (b x (1:X))) ((y*x)*(b x (1:X))) ((b x (1:X))*(b (b (y*x) y) y)) (Eq.symm (e314 y x)) (e15929 x y)))
theorem e15931 [Identities X] (x y z u : X) : (K x (L (b y z) y u)) = (K x (b (u*y) (u*z))) :=
  (e12526 (K x (L (b y z) y u)) (L (K x (b y z)) z u) (K x (b (u*y) (u*z))) (Eq.symm (e7176 x y z u)) (e2487 x y z u))
theorem e15932 [Identities X] (x y z u : X) : (K x (L (b y (b (b (z*u) z) z)) y (b u (1:X)))) = (K x (b ((b u (1:X))*y) (R z u (b u (1:X))))) :=
  (Eq.trans (e15931 x y (b (b (z*u) z) z) (b u (1:X))) (congrArg (fun j : X => (K x (b ((b u (1:X))*y) j))) (e15930 u z)))
theorem e15933 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (b y (b (b (z*u) z) w)) y (b u (1:X)))) = (K x (b ((b (z*u) z)*y) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e212 y (b (z*u) z) w))) (e15250 x (b y (b (b (z*u) z) w)) y z u)))
theorem e15934 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b ((b (y*z) y)*u) y)) = (K x (b ((b z (1:X))*u) (R y z (b z (1:X))))) :=
  (Eq.symm (e12526 (K x (b ((b z (1:X))*u) (R y z (b z (1:X))))) (K x (L (b u (b (b (y*z) y) y)) u (b z (1:X)))) (K x (b ((b (y*z) y)*u) y)) (Eq.symm (e15932 x u y z)) (e15933 x u y z y)))
theorem e15935 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b ((b (y*z) y)*u) y)) = (K x (b ((b z (1:X))*u) (L y z (b z (1:X))))) :=
  (Eq.symm (e12439 (K x (b ((b z (1:X))*u) (L y z (b z (1:X))))) (K x (b ((b z (1:X))*u) (R y z (b z (1:X))))) (K x (b ((b (y*z) y)*u) y)) (Eq.symm (e15928 x ((b z (1:X))*u) y z)) (e15934 x y z u)))
theorem e15936 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b y (z*u)) y (b z (1:X)))) = (K x (b ((b z (1:X))*y) (L u z (b z (1:X))))) :=
  (Eq.trans (e15931 x y (z*u) (b z (1:X))) (congrArg (fun j : X => (K x (b ((b z (1:X))*y) j))) (e12529 z u)))
theorem e15937 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b ((b y (1:X))*z) (L u y (b y (1:X))))) = (K x (b (b y z) u)) :=
  (e12526 (K x (b ((b y (1:X))*z) (L u y (b y (1:X))))) (K x (L (b z (y*u)) z (b y (1:X)))) (K x (b (b y z) u)) (Eq.symm (e15936 x z y u)) (e15278 x z y u))
theorem e15938 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b ((b (y*z) y)*u) y)) = (K x (b (b z u) y)) :=
  (e12526 (K x (b ((b (y*z) y)*u) y)) (K x (b ((b z (1:X))*u) (L y z (b z (1:X))))) (K x (b (b z u) y)) (e15935 x y z u) (e15937 x z u y))
theorem e15939 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (b (s y z) u) z)) = (K x (b ((s z y)*u) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (j*u) z))) (e12919 z y))) (e15938 x z (s y z) u)))
theorem e15940 [Identities X] (x y z u : X) : (K x (L (b y z) z u)) = (K x (L (b y z) y u)) :=
  (Eq.symm (e12526 (K x (L (b y z) y u)) (L (K x (b y z)) z u) (K x (L (b y z) z u)) (Eq.symm (e7176 x y z u)) (e3793 x (b y z) z u)))
theorem e15941 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b y (z*u)) u (b z (1:X)))) = (K x (L (b y (z*u)) y (b z (1:X)))) :=
  (Eq.symm (e12526 (K x (L (b y (z*u)) y (b z (1:X)))) (K x (L (b y (z*u)) (z*u) (b z (1:X)))) (K x (L (b y (z*u)) u (b z (1:X)))) (Eq.symm (e15940 x y (z*u) (b z (1:X)))) (e15903 x (b y (z*u)) z u)))
theorem e15942 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b y (z*u)) u (b z (1:X)))) = (K x (b (b z y) u)) :=
  (Eq.symm (e12439 (K x (b (b z y) u)) (K x (L (b y (z*u)) y (b z (1:X)))) (K x (L (b y (z*u)) u (b z (1:X)))) (Eq.symm (e15278 x y z u)) (e15941 x y z u)))
theorem e15943 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b y ((s z u)*u)) u (b (s z u) (1:X)))) = (K x (b ((s u z)*y) u)) :=
  (Eq.symm (e12439 (K x (b ((s u z)*y) u)) (K x (b (b (s z u) y) u)) (K x (L (b y ((s z u)*u)) u (b (s z u) (1:X)))) (Eq.symm (e15939 x z u y)) (e15942 x y (s z u) u)))
theorem e15944 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b y z) u (b (s z u) (1:X)))) = (K x (b ((s u z)*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (b y j) u (b (s z u) (1:X))))) (e17 z u))) (e15943 x y z u))
theorem e15945 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b y z) u (b (b u z) (1:X)))) = (K x (b ((s u z)*y) u)) :=
  (e15927 x (b y z) u z u (1:X) (K x (b ((s u z)*y) u)) (e15944 x y z u))
theorem e15946 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b y z) u (b z u))) = (K x (b ((s u z)*y) u)) :=
  (e15895 x (b y z) u u z (K x (b ((s u z)*y) u)) (e15945 x y z u))
theorem e15947 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y ((T z u)*(b u y)))) = (K x (b ((s y u)*z) y)) :=
  (e12526 (K x (s y ((T z u)*(b u y)))) (K x (L (b z u) y (b u y))) (K x (b ((s y u)*z) y)) (e15924 x y z u) (e15946 x z u y))
theorem e15948 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b y z) u (b y u))) = (K x (b u ((s u y)*z))) :=
  (Eq.trans (e14980 x (b y z) u y) (congrArg (fun j : X => (K x j)) (e12553 y z u)))
theorem e15949 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (y*(b z u)) (z*(b z u)))) = (K x (L (s y z) u (b z u))) :=
  (Eq.symm (e12526 (K x (L (s y z) u (b z u))) (K x (L (s y z) z (b z u))) (K x (s (y*(b z u)) (z*(b z u)))) (e14980 x (s y z) u z) (e10251 x y z (b z u))))
theorem e15950 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (s y z) u (b z u))) = (K x (s (y*(b z u)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (y*(b z u)) j))) (e3 z u))) (e15949 x y z u)))
theorem e15951 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (s y (T z u)) w (b z w))) = (K x (s (y*(b (T z u) w)) w)) :=
  (Eq.symm (e12526 (K x (s (y*(b (T z u) w)) w)) (K x (L (s y (T z u)) w (b (T z u) w))) (K x (L (s y (T z u)) w (b z w))) (Eq.symm (e15950 x y (T z u) w)) (e14617 x (s y (T z u)) w z u w)))
theorem e15952 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b y z) u (b y u))) = (K x (s (z*(b (T y z) u)) u)) :=
  (e12526 (K x (L (b y z) u (b y u))) (K x (L (s z (T y z)) u (b y u))) (K x (s (z*(b (T y z) u)) u)) (Eq.symm (e15923 x z y u (b y u))) (e15951 x z y z u))
theorem e15953 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (y*(b (T z y) u)) u)) = (K x (b u ((s u z)*y))) :=
  (Eq.symm (e12526 (K x (b u ((s u z)*y))) (K x (L (b z y) u (b z u))) (K x (s (y*(b (T z y) u)) u)) (Eq.symm (e15948 x z y u)) (e15952 x z y u)))
theorem e15954 [Identities X] (x y z u w : X) : (K x (L (T (T y z) z) u w)) = (K x (L y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e41 (T y z) z u w)))) (e13883 x y z u w))
theorem e15955 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (T (b y z) z) u w)) = (K x (L (s z y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (T j z) u w))) (e12746 z y))) (e15954 x (s z y) z u w))
theorem e15956 [Identities X] (x y z : X) : (b (x*(y*(K (b z (1:X)) z))) (((K (b z (1:X)) z)*x)*(T y (K (b z (1:X)) z)))) = (a x (K (b z (1:X)) z) (T y (K (b z (1:X)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(K (b z (1:X)) z))) (j*(T y (K (b z (1:X)) z))))) (Eq.symm (e579 z x)))) (e3688 x y (K (b z (1:X)) z)))
theorem e15957 [Identities X] (x y z : X) : (b (x*(y*(K (b z (1:X)) z))) (((K (b z (1:X)) z)*x)*y)) = (a x (K (b z (1:X)) z) (T y (K (b z (1:X)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(K (b z (1:X)) z))) (((K (b z (1:X)) z)*x)*j))) (e578 y z))) (e15956 x y z))
theorem e15958 [Identities X] (x y z : X) : (b (x*(y*(K (b z (1:X)) z))) (((K (b z (1:X)) z)*x)*y)) = (a x (K (b z (1:X)) z) y) :=
  (Eq.trans (e15957 x y z) (congrArg (fun j : X => (a x (K (b z (1:X)) z) j)) (e578 y z)))
theorem e15959 [Identities X] (x y z : X) : (b (x*(y*(K (b z (1:X)) z))) ((K (b z (1:X)) z)*(x*y))) = (a x (K (b z (1:X)) z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(K (b z (1:X)) z))) j)) (e1573 z x y))) (e15958 x y z))
theorem e15960 [Identities X] (x y z : X) : (b (x*(y*(K (b z (1:X)) z))) ((K (b z (1:X)) z)*(x*y))) = (a x y (K (b z (1:X)) z)) :=
  (e12977 ((K (b z (1:X)) z)*(x*y)) ((x*y)*(K (b z (1:X)) z)) (x*(y*(K (b z (1:X)) z))) (a x y (K (b z (1:X)) z)) (e579 z (x*y)) (e4587 x y (K (b z (1:X)) z)))
theorem e15961 [Identities X] (x y z : X) : (b (x*(y*(K (b z (1:X)) z))) ((K (b z (1:X)) z)*(x*y))) = (1:X) :=
  (Eq.symm (e12467 (b (x*(y*(K (b z (1:X)) z))) ((K (b z (1:X)) z)*(x*y))) (a x y (K (b z (1:X)) z)) (1:X) (e15960 x y z) (Eq.symm (e3436 x y z))))
theorem e15962 [Identities X] (x y z : X) : (a x (K (b y (1:X)) y) z) = (1:X) :=
  (Eq.symm (e12467 (a x (K (b y (1:X)) y) z) (b (x*(z*(K (b y (1:X)) y))) ((K (b y (1:X)) y)*(x*z))) (1:X) (Eq.symm (e15959 x z y)) (Eq.symm (e15961 x z y))))
theorem e15963 [Identities X] (x y z : X) : (L x (K (b y (1:X)) y) z) = x :=
  (e265 z (K (b y (1:X)) y) x (e15962 z y x))
theorem e15964 [Identities X] (x y z : X) : ((x*(K (b y (1:X)) y))*z) = (x*((K (b y (1:X)) y)*z)) :=
  (Eq.symm (e12964 x (K (b y (1:X)) y) z ((x*(K (b y (1:X)) y))*z) (e15963 (s ((x*(K (b y (1:X)) y))*z) (x*(K (b y (1:X)) y))) y x)))
theorem e15965 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(K (b y (1:X)) y))*(b (b z (1:X)) (1:X))) = (x*z) :=
  (Eq.trans (e15964 x y (b (b z (1:X)) (1:X))) (congrArg (fun j : X => (x*j)) (e12690 y z)))
theorem e15966 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (b (b y (1:X)) (1:X))) = (x*(K (b z (1:X)) z)) :=
  (e19 (x*(K (b z (1:X)) z)) (b (b y (1:X)) (1:X)) (x*y) (e15965 x z y))
theorem e15967 [Identities X] [FlexibleAll X] (x y z : X) : ((s x y)*(K (b z (1:X)) z)) = (s x (b (b y (1:X)) (1:X))) :=
  (Eq.symm (e12526 (s x (b (b y (1:X)) (1:X))) (s ((s x y)*y) (b (b y (1:X)) (1:X))) ((s x y)*(K (b z (1:X)) z)) (Eq.symm (e13714 x y (b (b y (1:X)) (1:X)))) (e15966 (s x y) y z)))
theorem e15968 [Identities X] (x y z u w : X) : (K x (b y ((z*(K u x))*w))) = (K x (b y (z*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e13666 x u z w))) (e2895 x y (L (T u z) z w) ((z*(K u x))*w))))
theorem e15969 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y ((s z (b (b u (1:X)) (1:X)))*w))) = (K x (b y ((s z u)*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (j*w)))) (e15967 z u x))) (e15968 x y (s z u) (b x (1:X)) w))
theorem e15970 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (b (b y z) z) u w)) = (K x (L (T y z) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L j u w))) (e13789 z y))) (e15923 x z (b y z) u w)))
theorem e15971 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((b y (1:X))*z) u w)) = (K x (L (b y z) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L j u w))) (e12530 y z))) (e13676 x (b y z) y u w))
theorem e15972 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y ((s z (b (T (b u (1:X)) (K u w)) (1:X)))*v5))) = (K x (b y ((s z u)*v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y ((s z (b j (1:X)))*v5)))) (Eq.symm (e519 u w)))) (e15969 x y z u v5))
theorem e15973 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y ((s y (b (T (b z (1:X)) (K z u)) (1:X)))*w))) = (K x (L (b z w) y (b z y))) :=
  (Eq.symm (e12439 (K x (L (b z w) y (b z y))) (K x (b y ((s y z)*w))) (K x (b y ((s y (b (T (b z (1:X)) (K z u)) (1:X)))*w))) (e15948 x z w y) (e15972 x y y z u w)))
theorem e15974 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y ((s y (b (T (b z (1:X)) (K z u)) (1:X)))*w))) = (K x (L ((b z (1:X))*w) y (b z y))) :=
  (Eq.symm (e12439 (K x (L ((b z (1:X))*w) y (b z y))) (K x (L (b z w) y (b z y))) (K x (b y ((s y (b (T (b z (1:X)) (K z u)) (1:X)))*w))) (e15971 x z w y (b z y)) (e15973 x y z u w)))
theorem e15975 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L ((b y (1:X))*z) u (b y u))) = (K x (b u ((s u (b (b y (1:X)) (1:X)))*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b u ((s u (b j (1:X)))*z)))) (e577 (b y (1:X)) y))) (e15974 x u y (b y (1:X)) z)))
theorem e15976 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((b (b (b y z) z) (1:X))*u) w (b y w))) = (K x (b w ((s w (b (b (b (b y z) z) (1:X)) (1:X)))*u))) :=
  (Eq.symm (e12526 (K x (b w ((s w (b (b (b (b y z) z) (1:X)) (1:X)))*u))) (K x (L ((b (b (b y z) z) (1:X))*u) w (b (b (b y z) z) w))) (K x (L ((b (b (b y z) z) (1:X))*u) w (b y w))) (Eq.symm (e15975 x (b (b y z) z) u w)) (e15896 x ((b (b (b y z) z) (1:X))*u) w y z w)))
theorem e15977 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (b (b (b y z) z) u) w (b y w))) = (K x (b w ((s w (b (b (b (b y z) z) (1:X)) (1:X)))*u))) :=
  (e12526 (K x (L (b (b (b y z) z) u) w (b y w))) (K x (L ((b (b (b y z) z) (1:X))*u) w (b y w))) (K x (b w ((s w (b (b (b (b y z) z) (1:X)) (1:X)))*u))) (Eq.symm (e15971 x (b (b y z) z) u w (b y w))) (e15976 x y z u w))
theorem e15978 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (T (b y z) z) u (b y u))) = (K x (b u ((s u (b (b (b (b y z) z) (1:X)) (1:X)))*z))) :=
  (e12526 (K x (L (T (b y z) z) u (b y u))) (K x (L (b (b (b y z) z) z) u (b y u))) (K x (b u ((s u (b (b (b (b y z) z) (1:X)) (1:X)))*z))) (Eq.symm (e15970 x (b y z) z u (b y u))) (e15977 x y z z u))
theorem e15979 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (s y z) u (b z u))) = (K x (b u ((s u (b (b (b (b z y) y) (1:X)) (1:X)))*y))) :=
  (e12526 (K x (L (s y z) u (b z u))) (K x (L (T (b z y) y) u (b z u))) (K x (b u ((s u (b (b (b (b z y) y) (1:X)) (1:X)))*y))) (Eq.symm (e15955 x z y u (b z u))) (e15978 x z y u))
theorem e15980 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y ((s y (b (b (b (b z u) u) (1:X)) (1:X)))*u))) = (K x (s (u*(b z y)) y)) :=
  (Eq.symm (e12526 (K x (s (u*(b z y)) y)) (K x (L (s u z) y (b z y))) (K x (b y ((s y (b (b (b (b z u) u) (1:X)) (1:X)))*u))) (Eq.symm (e15950 x u z y)) (e15979 x u z y)))
theorem e15981 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y ((s y (b (b z u) u))*u))) = (K x (s (u*(b z y)) y)) :=
  (e12526 (K x (b y ((s y (b (b z u) u))*u))) (K x (b y ((s y (b (b (b (b z u) u) (1:X)) (1:X)))*u))) (K x (s (u*(b z y)) y)) (Eq.symm (e15969 x y y (b (b z u) u) u)) (e15980 x y z u))
theorem e15982 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z (b (T (b u (1:X)) w) v5))) = ((a x z (K (u*v5) y))*(K x y)) :=
  (Eq.trans (e15925 x y z (b u (1:X)) w v5) (congrArg (fun j : X => ((a x z j)*(K x y))) (e14848 u v5 y)))
theorem e15983 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z (b (T (b u (1:X)) w) v5))) = (K x (L y z (u*v5))) :=
  (Eq.symm (e12439 (K x (L y z (u*v5))) ((a x z (K (u*v5) y))*(K x y)) (K x (L y z (b (T (b u (1:X)) w) v5))) (Eq.symm (e13695 x z (u*v5) y)) (e15982 x y z u w v5)))
theorem e15984 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (b (b u (1:X)) w))) = (K x (L y z (u*w))) :=
  (e15926 x y z (b u (1:X)) (1:X) w (K x (L y z (u*w))) (e15983 x y z u (1:X) w))
theorem e15985 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (L y z (b (b (b u w) w) v5))) = v6 → (K x (L y z (b u v5))) = v6 :=
  fun h1 => (e15926 x y z u (b u w) v5 v6 (Eq.trans (congrArg (fun j : X => (K x (L y z (b j v5)))) (e145 u w)) h1))
theorem e15986 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z ((b u (1:X))*w))) = v5 → (K x (L y z (b u w))) = v5 :=
  fun h1 => (e15985 x y z u (1:X) w v5 (Eq.trans (e15984 x y z (b u (1:X)) w) h1))
theorem e15987 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (b y ((b u y)*w)))) = ((K x y)*(a x z (K (b u w) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(a x z j))) (e13631 y u w))) (e14489 x y z (b y ((b u y)*w)))))
theorem e15988 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (b y ((b u y)*w)))) = (K x (L y z (b u w))) :=
  (Eq.symm (e12439 (K x (L y z (b u w))) ((K x y)*(a x z (K (b u w) y))) (K x (L y z (b y ((b u y)*w)))) (Eq.symm (e14489 x y z (b u w))) (e15987 x y z u w)))
theorem e15989 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z ((b u y)*w))) = (K x (L y z (b u w))) :=
  (e12526 (K x (L y z ((b u y)*w))) (K x (L y z (b y ((b u y)*w)))) (K x (L y z (b u w))) (Eq.symm (e14647 x y z ((b u y)*w))) (e15988 x y z u w))
theorem e15990 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (y*z) u ((T y z)*w))) = (K x (L (y*z) u (b z w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (y*z) u (j*w)))) (Eq.symm (e13 y z)))) (e15989 x (y*z) u z w))
theorem e15991 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z ((T u w)*v5))) = (K x (L y z (u*v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y z j))) (e2577 u w v5))) (e14616 x y z u w (u*v5)))
theorem e15992 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (y*z) u (b z w))) = (K x (L (y*z) u (y*w))) :=
  (e12526 (K x (L (y*z) u (b z w))) (K x (L (y*z) u ((T y z)*w))) (K x (L (y*z) u (y*w))) (Eq.symm (e15990 x y z u w)) (e15991 x (y*z) u y z w))
theorem e15993 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((b (s y z) (1:X))*(z*(s y z))) u ((b (s y z) (1:X))*w))) = (K x (L ((b (b z y) (1:X))*y) u (b (z*(s y z)) w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L j u (b (z*(s y z)) w)))) (e14847 y z))) (e15992 x (b (s y z) (1:X)) (z*(s y z)) u w)))
theorem e15994 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (L y z (b (u*(s w v5)) v6))) = (K x (L y z (b (u*(b v5 w)) v6))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y z (b j v6)))) (e2804 u w v5))) (e14601 x y z (u*(s w v5)) (b v5 w) v5 v6)))
theorem e15995 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((b (s y z) (1:X))*(z*(s y z))) u ((b (s y z) (1:X))*w))) = (K x (L ((b (b z y) (1:X))*y) u (b (z*(b z y)) w))) :=
  (e12526 (K x (L ((b (s y z) (1:X))*(z*(s y z))) u ((b (s y z) (1:X))*w))) (K x (L ((b (b z y) (1:X))*y) u (b (z*(s y z)) w))) (K x (L ((b (b z y) (1:X))*y) u (b (z*(b z y)) w))) (e15993 x y z u w) (e15994 x ((b (b z y) (1:X))*y) u z y z w))
theorem e15996 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((b (s y z) (1:X))*(z*(s y z))) u ((b (s y z) (1:X))*w))) = (K x (L ((b (b z y) (1:X))*y) u (b y w))) :=
  (Eq.trans (e15995 x y z u w) (congrArg (fun j : X => (K x (L ((b (b z y) (1:X))*y) u (b j w)))) (e3 z y)))
theorem e15997 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((b (s y z) (1:X))*(z*(s y z))) u ((b (s y z) (1:X))*w))) = (K x (L (b (b z y) y) u (b y w))) :=
  (Eq.symm (e12439 (K x (L (b (b z y) y) u (b y w))) (K x (L ((b (b z y) (1:X))*y) u (b y w))) (K x (L ((b (s y z) (1:X))*(z*(s y z))) u ((b (s y z) (1:X))*w))) (Eq.symm (e15971 x (b z y) y u (b y w))) (e15996 x y z u w)))
theorem e15998 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((b (s y z) (1:X))*(z*(s y z))) u ((b (s y z) (1:X))*w))) = (K x (L (T z y) u (b y w))) :=
  (Eq.symm (e12439 (K x (L (T z y) u (b y w))) (K x (L (b (b z y) y) u (b y w))) (K x (L ((b (s y z) (1:X))*(z*(s y z))) u ((b (s y z) (1:X))*w))) (Eq.symm (e15970 x z y u (b y w))) (e15997 x y z u w)))
theorem e15999 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((b (b y z) (1:X))*z) u ((b (s z y) (1:X))*w))) = (K x (L (T y z) u (b z w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L j u ((b (s z y) (1:X))*w)))) (e14847 z y))) (e15998 x z y u w))
theorem e16000 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((b (b y z) (1:X))*z) u (b (s z y) w))) = (K x (L (T y z) u (b z w))) :=
  (e15986 x ((b (b y z) (1:X))*z) u (s z y) w (K x (L (T y z) u (b z w))) (e15999 x y z u w))
theorem e16001 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L ((b (b y z) (1:X))*z) u (b (b y z) w))) = (K x (L (T y z) u (b z w))) :=
  (e15927 x ((b (b y z) (1:X))*z) u z y w (K x (L (T y z) u (b z w))) (e16000 x y z u w))
theorem e16002 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (b (b y z) z) u (b (b y z) w))) = (K x (L (T y z) u (b z w))) :=
  (e12526 (K x (L (b (b y z) z) u (b (b y z) w))) (K x (L ((b (b y z) (1:X))*z) u (b (b y z) w))) (K x (L (T y z) u (b z w))) (Eq.symm (e15971 x (b y z) z u (b (b y z) w))) (e16001 x y z u w))
theorem e16003 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y ((s y (b z u))*u))) = (K x (L (T z u) y (b u y))) :=
  (e12526 (K x (b y ((s y (b z u))*u))) (K x (L (b (b z u) u) y (b (b z u) y))) (K x (L (T z u) y (b u y))) (Eq.symm (e15948 x (b z u) u y)) (e16002 x z u y y))
theorem e16004 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (T (b y z) z) u (b z u))) = (K x (s (z*(b y u)) u)) :=
  (Eq.symm (e12526 (K x (s (z*(b y u)) u)) (K x (b u ((s u (b (b y z) z))*z))) (K x (L (T (b y z) z) u (b z u))) (Eq.symm (e15981 x u y z)) (e16003 x u (b y z) z)))
theorem e16005 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (s y z) u (b y u))) = (K x (s (y*(b z u)) u)) :=
  (e12526 (K x (L (s y z) u (b y u))) (K x (L (T (b z y) y) u (b y u))) (K x (s (y*(b z u)) u)) (Eq.symm (e15955 x z y u (b y u))) (e16004 x z y u))
theorem e16006 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (y*(b z u)) u)) = (K x (s u (z*(b y u)))) :=
  (Eq.symm (e12526 (K x (s u (z*(b y u)))) (K x (L (s y z) u (b y u))) (K x (s (y*(b z u)) u)) (Eq.symm (e15918 x y z u)) (e16005 x y z u)))
theorem e16007 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s y ((T z u)*(b u y)))) = (K x (b y ((s y z)*u))) :=
  (Eq.symm (e12526 (K x (b y ((s y z)*u))) (K x (s (u*(b (T z u) y)) y)) (K x (s y ((T z u)*(b u y)))) (Eq.symm (e15953 x u z y)) (e16006 x u (T z u) y)))
theorem e16008 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b ((s y z)*u) y)) = (K x (b y ((s y u)*z))) :=
  (e12526 (K x (b ((s y z)*u) y)) (K x (s y ((T u z)*(b z y)))) (K x (b y ((s y u)*z))) (Eq.symm (e15947 x y u z)) (e16007 x y u z))
theorem e16009 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (b ((s y z)*u) y) w)) = (T (K x (b y ((s y u)*z))) w) :=
  (Eq.trans (e2558 x (b ((s y z)*u) y) w) (congrArg (fun j : X => (T j w)) (e16008 x y z u)))
theorem e16010 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (T (b ((s y z)*u) y) w)) = (K x (T (b y ((s y u)*z)) w)) :=
  (Eq.symm (e12439 (K x (T (b y ((s y u)*z)) w)) (T (K x (b y ((s y u)*z))) w) (K x (T (b ((s y z)*u) y) w)) (e2558 x (b y ((s y u)*z)) w) (e16009 x y z u w)))
theorem e16011 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b y ((s y z)*u)) y)) = (K x (s y ((s y u)*z))) :=
  (Eq.symm (e13773 x ((s y u)*z) y (K x (T (b y ((s y z)*u)) y)) (e16010 x y u z y)))
theorem e16012 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s ((s y z)*u) y)) = (K x (s y ((s y u)*z))) :=
  (e13741 x y ((s y z)*u) (K x (s y ((s y u)*z))) (e16011 x y z u))
theorem e16013 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s ((s y (b (y*z) y))*u) y)) = (K x (s y (s (s y u) z))) :=
  (Eq.symm (e12439 (K x (s y (s (s y u) z))) (K x (s y ((s y u)*(b (y*z) y)))) (K x (s ((s y (b (y*z) y))*u) y)) (Eq.symm (e15920 x y (s y u) z)) (e16012 x y (b (y*z) y) u)))
theorem e16014 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s ((y*z)*u) y)) = (K x (s y (s (s y u) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (j*u) y))) (e165 y (y*z)))) (e16013 x y z u))
theorem e16015 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s ((y*z)*(L (b u (1:X)) u y)) y)) = (K x (s y (s (y*u) z))) :=
  (Eq.trans (e16014 x y z (L (b u (1:X)) u y)) (congrArg (fun j : X => (K x (s y (s j z)))) (e349 y u)))
theorem e16016 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (s (y*z) u) y)) = (K x (s y (s (y*u) z))) :=
  (e12526 (K x (s (s (y*z) u) y)) (K x (s ((y*z)*(L (b u (1:X)) u y)) y)) (K x (s y (s (y*u) z))) (Eq.symm (e15915 x (y*z) u y)) (e16015 x y z u))
theorem e16017 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (s (s (y*z) u) y)) = (K x (y*(s z (y*u)))) :=
  (e12526 (K x (s (s (y*z) u) y)) (K x (s y (s (y*u) z))) (K x (y*(s z (y*u)))) (e16016 x y z u) (e15220 x y (y*u) z))
theorem e16018 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (T (b y (b z (u*y))) u)) = (K x (y*(s u (y*z)))) :=
  (e12526 (K x (T (b y (b z (u*y))) u)) (K x (s (s (y*u) z) y)) (K x (y*(s u (y*z)))) (e15837 x y z u) (e16017 x y u z))
theorem e16019 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (T (b x (b y (z*x))) z) u) = (s w ((K u (x*(s z (x*y))))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s w (j*w))) (e16018 u x y z))) (e2831 w u (T (b x (b y (z*x))) z))))
theorem e16020 [Identities X] [FlexibleAll X] (x y z u : X) : (K (T (b x (b y (z*x))) z) u) = (K (x*(s z (x*y))) u) :=
  (Eq.symm (e12439 (K (x*(s z (x*y))) u) (s (1:X) ((K u (x*(s z (x*y))))*(1:X))) (K (T (b x (b y (z*x))) z) u) (Eq.symm (e2831 (1:X) u (x*(s z (x*y))))) (e16019 x y z u (1:X))))
theorem e16021 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (b y (z*x))) (T u z)) = (K (x*(s z (x*y))) u) :=
  (e13652 (b x (b y (z*x))) z u (K (x*(s z (x*y))) u) (e16020 x y z u))
theorem e16022 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b ((s y (z*y))*u) y)) = (K x (b (b z u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (j*u) y))) (Eq.symm (e12880 y z)))) (e15938 x y z u))
theorem e16023 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y ((s y z)*(u*y)))) = (K x (b (b u z) y)) :=
  (Eq.symm (e12526 (K x (b (b u z) y)) (K x (b ((s y (u*y))*z) y)) (K x (b y ((s y z)*(u*y)))) (Eq.symm (e16022 x y u z)) (e16008 x y (u*y) z)))
theorem e16024 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (b y (z*u)) u)) = (K x (b u (b z (y*u)))) :=
  (Eq.symm (e12526 (K x (b u (b z (y*u)))) (K x (b u ((s u (z*u))*(y*u)))) (K x (b (b y (z*u)) u)) (Eq.symm (e15906 x u z (y*u))) (e16023 x u (z*u) y)))
theorem e16025 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x ((K y (b z (b u (w*z))))*x)) = (K (b (b w (u*z)) z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (j*x))) (e16024 y w u z))) (e2831 x y (b (b w (u*z)) z)))
theorem e16026 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b (b x (y*z)) z) u) = w → (K (b z (b y (x*z))) u) = w :=
  fun h1 => (e13732 (K (b z (b y (x*z))) u) u (b z (b y (x*z))) w (Eq.trans (e16025 (K (b z (b y (x*z))) u) u z y x) h1))
theorem e16027 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (a x y x) (z*u)) = (z*(b (a w v5 w) u)) :=
  (e12425 (a x y x) (b (a x y x) (z*u)) (z*((a w v5 w)*(b (a w v5 w) u))) (z*(b (a w v5 w) u)) (e415 (a x y x) z u (a w v5 w)) (e12648 x y z (b (a w v5 w) u) w v5))
theorem e16028 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b (a x y x) z) u) = (K z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e13707 z (1:X) x y))) (e2512 z (1:X) u))
theorem e16029 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (x*(b (a y z y) u)) w) = (K (x*u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e16027 (1:X) (1:X) x u y z))) (e16028 (1:X) (1:X) (x*u) w))
theorem e16030 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (b (a x y x) (z*u)) = (z*w) → (b (a v5 v6 v5) u) = w :=
  fun h1 => (e24 z (b (a v5 v6 v5) u) w (Eq.trans (Eq.symm (e16027 x y z u v5 v6)) h1))
theorem e16031 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (a x y x) z) = ((L u w u)*(b u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x y x) j)) (e3 u z))) (e13709 x y u (b u z) w))
theorem e16032 [Identities X] (x y z : X) : ((T x (x*y))*((K y x)*z)) = ((L x y x)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e5380 x y))) (e5558 x (x*y) y z)))
theorem e16033 [Identities X] (x y z u : X) : ((T x y)*((K z x)*(b x u))) = ((K x y)*((K z x)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e7975 x z u))) (e2577 x y ((K z x)*(b x u)))))
theorem e16034 [Identities X] (x y z : X) : ((K x (x*y))*((K y x)*z)) = ((L x y x)*(b x z)) :=
  (Eq.symm (e12526 ((L x y x)*(b x z)) ((T x (x*y))*((K y x)*(b x z))) ((K x (x*y))*((K y x)*z)) (Eq.symm (e16032 x y (b x z))) (e16033 x (x*y) y z)))
theorem e16035 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (a x y x) z) = ((K u (u*w))*((K w u)*z)) :=
  (e12439 (b (a x y x) z) ((L u w u)*(b u z)) ((K u (u*w))*((K w u)*z)) (e16031 x y z u w) (e16034 u w z))
theorem e16036 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (a x y x) z) = ((K u w)*((K w (w*u))*z)) :=
  (e16030 (1:X) (1:X) (K w (w*u)) z ((K u w)*((K w (w*u))*z)) x y (e16035 (1:X) (1:X) ((K w (w*u))*z) w u))
theorem e16037 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (T y z))*(L u (K y z) (b x y))) = ((b x y)*((K y z)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L u (K y z) (b x y)))) (e12933 x y z))) (e37 (b x y) (K y z) u))
theorem e16038 [Identities X] (x y z u w : X) : ((x*y)*(K z (K u w))) = (x*((K z (K w u))*y)) :=
  (Eq.trans (e13341 x y z u w) (congrArg (fun j : X => (x*j)) (Eq.symm (e10994 z w u y))))
theorem e16039 [Identities X] (x y z u w : X) : ((K x (K y z))*(u*w)) = (u*((K z (K y x))*w)) :=
  (e14125 (u*w) z x y (u*((K z (K y x))*w)) (e16038 u w z x y))
theorem e16040 [Identities X] [FlexibleAll X] (x y z u w : X) : (((K x (K y z))*u)*w) = ((K z (K x y))*(u*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(u*w))) (e13577 y z x u w))) (e14730 y z x u w)))
theorem e16041 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((x*((K y (K z u))*w))*v5) = ((K y (K u z))*((x*w)*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*v5)) (e16039 u z y x w))) (e16040 u z y (x*w) v5))
theorem e16042 [Identities X] (x y z u w : X) : ((x*(K y (K z u)))*w) = (x*((K y (K z u))*w)) :=
  (Eq.trans (e14734 x y z u w) (congrArg (fun j : X => (x*j)) (Eq.symm (e10988 y z u w))))
theorem e16043 [Identities X] (x y z u w v5 : X) : (s ((x*((K y (K z u))*w))*v5) (w*v5)) = (R (x*(K y (K z u))) w v5) :=
  (Eq.symm (Eq.trans (e48 (x*(K y (K z u))) w v5) (congrArg (fun j : X => (s (j*v5) (w*v5))) (e16042 x y z u w))))
theorem e16044 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (s ((K x (K y z))*((u*w)*v5)) (w*v5)) = (R (u*(K x (K z y))) w v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (w*v5))) (e16041 u x z y w v5))) (e16043 u x z y w v5))
theorem e16045 [Identities X] (x y z u : X) : ((K x (K y z))*u) = (u*(K z (K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (u*j)) (e10807 x y z u))) (e8307 u x y z)))
theorem e16046 [Identities X] (x y z u w v5 : X) : (L x y (K z (K u w))) = v5 → x = v5 :=
  fun h1 => (e12492 x y (K z (K u w)) v5 (Eq.trans h1 (Eq.symm (e13177 v5 y z u w))))
theorem e16047 [Identities X] (x y z u w v5 : X) : (R x y (K z (K u w))) = v5 → x = v5 :=
  fun h1 => (e16046 x y z u w v5 (Eq.trans (Eq.symm (e10916 x y z (K u w))) h1))
theorem e16048 [Identities X] (x y z u w : X) : (b ((K x (K y z))*u) w) = ((K x (K z y))*(b u w)) :=
  (Eq.symm (e12439 ((K x (K z y))*(b u w)) ((b u w)*(K x (K y z))) (b ((K x (K y z))*u) w) (e10994 x z y (b u w)) (e13347 x y z u w)))
theorem e16049 [Identities X] (x y z u w : X) : (b (x*(K y (K z u))) w) = ((K y (K u z))*(b x w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j w)) (e10988 y z u x))) (e16048 y z u x w))
theorem e16050 [Identities X] (x y z u w v5 : X) : ((b (x*(K y (K z u))) w)*((K x (b (x*(K y (K z u))) w))*v5)) = ((s w (x*(K y (K z u))))*v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (x*(K y (K z u))) w)*(j*v5))) (e14306 x y z u (b (x*(K y (K z u))) w)))) (e12515 (x*(K y (K z u))) w v5))
theorem e16051 [Identities X] (x y z u w v5 : X) : (((K x (K y z))*(b u w))*((K u (b (u*(K x (K z y))) w))*v5)) = ((s w (u*(K x (K z y))))*v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K u (b (u*(K x (K z y))) w))*v5))) (e16049 u x z y w))) (e16050 u x z y w v5))
theorem e16052 [Identities X] (x y z u w v5 : X) : (((K x (K y z))*(b u w))*((K u ((K x (K y z))*(b u w)))*v5)) = ((s w (u*(K x (K z y))))*v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (K y z))*(b u w))*((K u j)*v5))) (e16049 u x z y w))) (e16051 x y z u w v5))
theorem e16053 [Identities X] (x y z u w v5 : X) : (((K x (K y z))*(b u w))*((K u (b u w))*v5)) = ((s w (u*(K x (K z y))))*v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (K y z))*(b u w))*(j*v5))) (e10951 u x y z (b u w)))) (e16052 x y z u w v5))
theorem e16054 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((K x (K y z))*((b u w)*((K u (b u w))*v5))) = ((s w (u*(K y (K x z))))*v5) :=
  (e12526 ((K x (K y z))*((b u w)*((K u (b u w))*v5))) (((K y (K z x))*(b u w))*((K u (b u w))*v5)) ((s w (u*(K y (K x z))))*v5) (Eq.symm (e16040 y z x (b u w) ((K u (b u w))*v5))) (e16053 y z x u w v5))
theorem e16055 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((s x (y*(K z (K u w))))*v5) = ((K u (K z w))*((s x y)*v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K u (K z w))*j)) (e12515 y x v5))) (e16054 u z w y x v5)))
theorem e16056 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x (y*(K z (K u w)))) = ((s x y)*(K w (K u z))) :=
  (Eq.symm (e12612 ((s x y)*(K w (K u z))) (K w (K u z)) ((K u (K z w))*((s x y)*(K w (K u z)))) (s x (y*(K z (K u w)))) (Eq.symm (e16045 u z w ((s x y)*(K w (K u z))))) (e16055 x y z u w (K w (K u z)))))
theorem e16057 [Identities X] (x y z u : X) : (x*(K y (K z u))) = (x*(K z (K y u))) :=
  (e636 (K y (K z u)) (K z (K y u)) x (e2620 y z u))
theorem e16058 [Identities X] (x y z u w : X) : (R (s x (s y (K z (K u w)))) (s y (K z (K u w))) (K z (K u w))) = (s (x*(K u (K z w))) y) :=
  (Eq.trans (e179 x y (K z (K u w))) (congrArg (fun j : X => (s j y)) (e16057 x z u w)))
theorem e16059 [Identities X] (x y z u w : X) : (R (s x (y*(K (K z u) w))) (s y (K w (K z u))) (K w (K z u))) = (s (x*(K z (K w u))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s x j) (s y (K w (K z u))) (K w (K z u)))) (e2795 y w (K z u)))) (e16058 x y w z u))
theorem e16060 [Identities X] (x y z u w : X) : (R (s x (y*(K z (K u w)))) (s y (K w (K z u))) (K w (K z u))) = (s (x*(K z (K w u))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s x (y*j)) (s y (K w (K z u))) (K w (K z u)))) (e2589 z u w))) (e16059 x y z u w))
theorem e16061 [Identities X] [FlexibleAll X] (x y z u w : X) : (R ((s x y)*(K z (K u w))) (s y (K z (K w u))) (K z (K w u))) = (s (x*(K w (K z u))) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (s y (K z (K w u))) (K z (K w u)))) (e16056 x y w u z))) (e16060 x y w u z))
theorem e16062 [Identities X] [FlexibleAll X] (x y z u w : X) : (s (x*(K y (K z u))) w) = ((s x w)*(K z (K u y))) :=
  (Eq.symm (e16047 ((s x w)*(K z (K u y))) (s w (K z (K y u))) z y u (s (x*(K y (K z u))) w) (e16061 x w z u y)))
theorem e16063 [Identities X] [FlexibleAll X] (x y z u w : X) : (s ((K x (K y z))*u) w) = ((s u w)*(K x (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j w)) (Eq.symm (e16045 x y z u)))) (e16062 u z x y w))
theorem e16064 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((s ((x*y)*z) (y*z))*(K u (K w v5))) = (R (x*(K u (K v5 w))) y z) :=
  (Eq.symm (e12526 (R (x*(K u (K v5 w))) y z) (s ((K u (K w v5))*((x*y)*z)) (y*z)) ((s ((x*y)*z) (y*z))*(K u (K w v5))) (Eq.symm (e16044 u w v5 x y z)) (e16063 u w v5 ((x*y)*z) (y*z))))
theorem e16065 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R (x*(K y (K z u))) w v5) = ((R x w v5)*(K y (K u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (K u z)))) (Eq.symm (e48 x w v5)))) (e16064 x w v5 y u z)))
theorem e16066 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (s ((K x (K y z))*((u*w)*v5)) (((K x (K z y))*w)*v5)) = (R u ((K x (K z y))*w) v5) :=
  (Eq.symm (Eq.trans (e48 u ((K x (K z y))*w) v5) (congrArg (fun j : X => (s j (((K x (K z y))*w)*v5))) (e16041 u x z y w v5))))
theorem e16067 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (s ((K x (K y z))*((u*w)*v5)) ((K y (K x z))*(w*v5))) = (R u ((K x (K z y))*w) v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((K x (K y z))*((u*w)*v5)) j)) (e16040 x z y w v5))) (e16066 x y z u w v5))
theorem e16068 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x ((K y (K z u))*w)) = ((s x w)*(K z (K y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e16045 y z u w)))) (e16056 x w u y z))
theorem e16069 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((s ((K x (K y z))*((u*w)*v5)) (w*v5))*(K x (K y z))) = (R u ((K x (K z y))*w) v5) :=
  (Eq.symm (e12526 (R u ((K x (K z y))*w) v5) (s ((K x (K y z))*((u*w)*v5)) ((K y (K x z))*(w*v5))) ((s ((K x (K y z))*((u*w)*v5)) (w*v5))*(K x (K y z))) (Eq.symm (e16067 x y z u w v5)) (e16068 ((K x (K y z))*((u*w)*v5)) y x z (w*v5))))
theorem e16070 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((R (x*(K y (K z u))) w v5)*(K y (K u z))) = (R x ((K y (K z u))*w) v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (K u z)))) (e16044 y u z x w v5))) (e16069 y u z x w v5))
theorem e16071 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R ((x*(K y (K z u)))*(K y (K z u))) w v5) = (R x ((K y (K z u))*w) v5) :=
  (e12526 (R ((x*(K y (K z u)))*(K y (K z u))) w v5) ((R (x*(K y (K z u))) w v5)*(K y (K u z))) (R x ((K y (K z u))*w) v5) (e16065 (x*(K y (K z u))) y z u w v5) (e16070 x y z u w v5))
theorem e16072 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R (x*((K y (K z u))*(K y (K z u)))) w v5) = (R x ((K y (K z u))*w) v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j w v5)) (e14734 x y z u (K y (K z u))))) (e16071 x y z u w v5))
theorem e16073 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R x ((K y (K z u))*w) v5) = (R (x*(1:X)) w v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (x*j) w v5)) (e7437 y z u))) (e16072 x y z u w v5)))
theorem e16074 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R x ((K y (K z u))*w) v5) = (R x w v5) :=
  (Eq.trans (e16073 x y z u w v5) (congrArg (fun j : X => (R j w v5)) (e11 x)))
theorem e16075 [Identities X] [FlexibleAll X] (x y z u w : X) : (R x (K y (T z u)) w) = (R x (K y z) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j w)) (e4001 u z y))) (e16074 x u z y (K y z) w))
theorem e16076 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (K y (T z u)) w) = (R x (K y z) w) :=
  (e12526 (L x (K y (T z u)) w) (R x (K y (T z u)) w) (R x (K y z) w) (Eq.symm (e14101 x y (T z u) w)) (e16075 x y z u w))
theorem e16077 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (K y (T z u)) w) = (L x (K y z) w) :=
  (Eq.symm (e12439 (L x (K y z) w) (R x (K y z) w) (L x (K y (T z u)) w) (Eq.symm (e14101 x y z w)) (e16076 x y z u w)))
theorem e16078 [Identities X] (x y z : X) : (K x (K (b y x) z)) = (K x (K y z)) :=
  (Eq.symm (e12439 (K x (K y z)) (K z (K x (b y x))) (K x (K (b y x) z)) (Eq.symm (e14808 z x y)) (e2590 x (b y x) z)))
theorem e16079 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x y) (K ((b z (T y x))*(K x y)) (b (K x y) (1:X)))) = (s (R (b z (T y x)) (K x y) (b (K x y) (1:X))) (b z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (R (b z (T y x)) (K x y) (b (K x y) (1:X))) j)) (e12937 z y x))) (e15351 (b z (T y x)) (K x y))))
theorem e16080 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x y) (K ((b z (T y x))*(K x y)) (b (K x y) (1:X)))) = (s (R (b z (T y x)) (K x y) (K y x)) (b z y)) :=
  (Eq.trans (e16079 x y z) (congrArg (fun j : X => (s (R (b z (T y x)) (K x y) j) (b z y))) (e2399 x y)))
theorem e16081 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x y) (K ((b z (T y x))*(K x y)) (b (K x y) (1:X)))) = (s (b z (T y x)) (b z y)) :=
  (Eq.trans (e16080 x y z) (congrArg (fun j : X => (s j (b z y))) (e3063 (b z (T y x)) x y x)))
theorem e16082 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x y) (K (b z y) (b (K x y) (1:X)))) = (s (b z (T y x)) (b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) (K j (b (K x y) (1:X))))) (e12937 z y x))) (e16081 x y z))
theorem e16083 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x y) (K (b z y) (K y x))) = (s (b z (T y x)) (b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) (K (b z y) j))) (e2399 x y))) (e16082 x y z))
theorem e16084 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x y) (K y (K (b z y) x))) = (s (b z (T y x)) (b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) j)) (e2620 (b z y) y x))) (e16083 x y z))
theorem e16085 [Identities X] [FlexibleAll X] (x y z : X) : (b (K x y) (K y (K z x))) = (s (b z (T y x)) (b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) j)) (e16078 y z x))) (e16084 x y z))
theorem e16086 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x (T y z)) (b x y)) = ((K y z)*(K y (K x z))) :=
  (Eq.symm (e13891 z y (K y (K x z)) (s (b x (T y z)) (b x y)) (e16085 z y x)))
theorem e16087 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x (T y z)) (b x y)) = (K y (T z x)) :=
  (Eq.symm (e12439 (K y (T z x)) ((K y z)*(K y (K x z))) (s (b x (T y z)) (b x y)) (Eq.symm (e4216 y z x)) (e16086 x y z)))
theorem e16088 [Identities X] (x y z u w v5 : X) : (K (x*(y*(K z (T u w)))) v5) = (K (x*(y*(K z u))) v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) v5)) (e11512 z u w y))) (e15721 x z u w (y*(K z u)) v5))
theorem e16089 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*(b y z)) (T u (b z y))) = (K ((b y z)*x) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((b y z)*x) j)) (e12840 u z y))) (e4746 (b y z) x (T u (b z y)))))
theorem e16090 [Identities X] (x y z u : X) : (K ((x*(s y z))*z) (T u y)) = (K (y*(R x (s y z) z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T u y))) (e751 x y z))) (e5155 (R x (s y z) z) y u))
theorem e16091 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x (T y z))*(R u (s (b x (T y z)) (b x y)) (b x y))) w) = (K ((u*(K y (T z x)))*(b x y)) (T w (b x (T y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((u*j)*(b x y)) (T w (b x (T y z))))) (e16087 x y z))) (e16090 u (b x (T y z)) (b x y) w)))
theorem e16092 [Identities X] (x y z u : X) : (K x (T y (b z y))) = u → (K x (T y z)) = u :=
  fun h1 => (e13650 x y z u (Eq.trans (e3363 x y y z) h1))
theorem e16093 [Identities X] (x y z u : X) : (K x (T y (b z (1:X)))) = u → (K x (T y z)) = u :=
  fun h1 => (e16092 x y z u (Eq.trans (Eq.symm (e10046 x y z)) h1))
theorem e16094 [Identities X] (x y z u w : X) : (K x (T y (b z u))) = w → (K x (T y (b u z))) = w :=
  fun h1 => (e16093 x y (b u z) w (Eq.trans (congrArg (fun j : X => (K x j)) (e2628 y u z)) h1))
theorem e16095 [Identities X] (x y z u w : X) : (K x (T y (b z (T u w)))) = (K x (T y (b u z))) :=
  (e16094 x y (T u w) z (K x (T y (b u z))) (e15105 x y u w z))
theorem e16096 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x (T y z))*(R u (s (b x (T y z)) (b x y)) (b x y))) w) = (K ((u*(K y (T z x)))*(b x y)) (T w (b y x))) :=
  (e12526 (K ((b x (T y z))*(R u (s (b x (T y z)) (b x y)) (b x y))) w) (K ((u*(K y (T z x)))*(b x y)) (T w (b x (T y z)))) (K ((u*(K y (T z x)))*(b x y)) (T w (b y x))) (e16091 x y z u w) (e16095 ((u*(K y (T z x)))*(b x y)) w x y z))
theorem e16097 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x (T y z))*(R u (s (b x (T y z)) (b x y)) (b x y))) w) = (K ((b x y)*(u*(K y (T z x)))) w) :=
  (Eq.symm (e12439 (K ((b x y)*(u*(K y (T z x)))) w) (K ((u*(K y (T z x)))*(b x y)) (T w (b y x))) (K ((b x (T y z))*(R u (s (b x (T y z)) (b x y)) (b x y))) w) (Eq.symm (e16089 (u*(K y (T z x))) x y w)) (e16096 x y z u w)))
theorem e16098 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x (T y z))*(R u (s (b x (T y z)) (b x y)) (b x y))) w) = (K ((b x y)*(u*(K y z))) w) :=
  (Eq.symm (e12439 (K ((b x y)*(u*(K y z))) w) (K ((b x y)*(u*(K y (T z x)))) w) (K ((b x (T y z))*(R u (s (b x (T y z)) (b x y)) (b x y))) w) (Eq.symm (e16088 (b x y) u y z x w)) (e16097 x y z u w)))
theorem e16099 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x (T y z))*(R u (s (b x (T y z)) (b x y)) (b x y))) w) = (K ((b x (T y z))*u) w) :=
  (e12526 (K ((b x (T y z))*(R u (s (b x (T y z)) (b x y)) (b x y))) w) (K ((b x y)*(u*(K y z))) w) (K ((b x (T y z))*u) w) (e16098 x y z u w) (e15714 x y u z w))
theorem e16100 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x (T y z))*(R u (K y (T z x)) (b x y))) w) = (K ((b x (T y z))*u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((b x (T y z))*(R u j (b x y))) w)) (e16087 x y z))) (e16099 x y z u w))
theorem e16101 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x (T y z))*(L u (K y (T z x)) (b x y))) w) = (K ((b x (T y z))*u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((b x (T y z))*j) w)) (e14101 u y (T z x) (b x y)))) (e16100 x y z u w))
theorem e16102 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x (T y z))*(L u (K y z) (b x y))) w) = (K ((b x (T y z))*u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((b x (T y z))*j) w)) (e16077 u y z x (b x y)))) (e16101 x y z u w))
theorem e16103 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x y)*((K y z)*u)) w) = (K ((b x (T y z))*u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e16037 x y z u))) (e16102 x y z u w))
theorem e16104 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K ((b x (T y z))*((K z (z*y))*u)) w) = (K ((b x y)*(b (a v5 v6 v5) u)) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((b x y)*j) w)) (Eq.symm (e16036 v5 v6 u y z)))) (e16103 x y z ((K z (z*y))*u) w)))
theorem e16105 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((b x (T y z))*((K z (z*y))*u)) w) = (K ((b x y)*u) w) :=
  (Eq.symm (e12439 (K ((b x y)*u) w) (K ((b x y)*(b (a (1:X) (1:X) (1:X)) u)) w) (K ((b x (T y z))*((K z (z*y))*u)) w) (Eq.symm (e16029 (b x y) (1:X) (1:X) u w)) (e16104 x y z u w (1:X) (1:X))))
theorem e16106 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*((b z (T y x))*u)) w) = (K ((b z y)*u) w) :=
  (e12526 (K ((K x y)*((b z (T y x))*u)) w) (K ((b z (T y x))*((K x (x*y))*u)) w) (K ((b z y)*u) w) (Eq.symm (e15726 (b z (T y x)) x y u w)) (e16105 z y x u w))
theorem e16107 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*(b (b x ((T x y)*z)) u)) w) = (K (b z u) w) :=
  (Eq.trans (e14717 x y ((T x y)*z) u w) (congrArg (fun j : X => (K (b j u) w)) (e9 (T x y) z)))
theorem e16108 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*(b ((K x y)*z) u)) w) = (K (b z u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((K x y)*(b j u)) w)) (e2704 x y z))) (e16107 x y z u w))
theorem e16109 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*(b (b (T y x) z) u)) w) = (K (b (b y z) u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((K x y)*(b j u)) w)) (e2842 x y z))) (e16108 x y (b y z) u w))
theorem e16110 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (s x ((K y (z*((b u w)*v5)))*x)) = (K (z*(b (b w u) v5)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (j*x))) (e15496 y z w u v5))) (e2831 x y (z*(b (b w u) v5))))
theorem e16111 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (x*(b (b y z) u)) w) = (K (x*((b z y)*u)) w) :=
  (Eq.symm (e13653 (1:X) w (x*((b z y)*u)) (K (x*(b (b y z) u)) w) (e16110 (1:X) w x z y u)))
theorem e16112 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*((b z (T y x))*u)) w) = (K (b (b y z) u) w) :=
  (Eq.symm (e12526 (K (b (b y z) u) w) (K ((K x y)*(b (b (T y x) z) u)) w) (K ((K x y)*((b z (T y x))*u)) w) (Eq.symm (e16109 x y z u w)) (e16111 (K x y) (T y x) z u w)))
theorem e16113 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b (b x y) z) u) = (K ((b y x)*z) u) :=
  (Eq.symm (e12526 (K ((b y x)*z) u) (K ((K (1:X) x)*((b y (T x (1:X)))*z)) u) (K (b (b x y) z) u) (Eq.symm (e16106 (1:X) x y z u)) (e16112 (1:X) x y z u)))
theorem e16114 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (b y (z*x))) u) = (K ((b (y*x) z)*x) u) :=
  (e16026 z y x u (K ((b (y*x) z)*x) u) (e16113 z (y*x) x u))
theorem e16115 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((b (x*y) z)*y) (T u z)) = (K (y*(s z (y*x))) u) :=
  (Eq.symm (e12526 (K (y*(s z (y*x))) u) (K (b y (b x (z*y))) (T u z)) (K ((b (x*y) z)*y) (T u z)) (Eq.symm (e16021 y x z u)) (e16114 y x z (T u z))))
theorem e16116 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((b (x*y) z)*(y*(K z ((b (x*y) z)*y)))) u) = (K (y*(s z (y*x))) u) :=
  (e12526 (K ((b (x*y) z)*(y*(K z ((b (x*y) z)*y)))) u) (K ((b (x*y) z)*y) (T u z)) (K (y*(s z (y*x))) u) (e15807 (b (x*y) z) y z u) (e16115 x y z u))
theorem e16117 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((b (x*y) z)*(y*(K z (z*(b (x*y) y))))) u) = (K (y*(s z (y*x))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((b (x*y) z)*(y*j)) u)) (e15806 z (x*y) y))) (e16116 x y z u))
theorem e16118 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((b (x*y) z)*(y*(K z (s z (T x y))))) u) = (K (y*(s z (y*x))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((b (x*y) z)*(y*j)) u)) (e15737 z z x y))) (e16117 x y z u))
theorem e16119 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((b (x*y) z)*(y*(K z (b (T x y) z)))) u) = (K (y*(s z (y*x))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((b (x*y) z)*(y*j)) u)) (e3150 z (T x y)))) (e16118 x y z u))
theorem e16120 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((b (x*y) z)*(y*(K z (T (b x z) y)))) u) = (K (y*(s z (y*x))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((b (x*y) z)*(y*j)) u)) (Eq.symm (e15736 z x y)))) (e16119 x y z u))
theorem e16121 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((b (x*y) z)*((K z (b x z))*y)) u) = (K (y*(s z (y*x))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((b (x*y) z)*j) u)) (e2557 y z (b x z)))) (e16120 x y z u))
theorem e16122 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((K x y)*((b (x*z) y)*z)) u) = (K (z*(s y (z*x))) u) :=
  (e12526 (K ((K x y)*((b (x*z) y)*z)) u) (K ((b (x*z) y)*((K y (b x y))*z)) u) (K (z*(s y (z*x))) u) (Eq.symm (e15728 (b (x*z) y) y x z u)) (e16121 x z y u))
theorem e16123 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((b (x*y) (T z x))*y) u) = (K (y*(s z (y*x))) u) :=
  (e12526 (K ((b (x*y) (T z x))*y) u) (K ((K x z)*((b (x*y) z)*y)) u) (K (y*(s z (y*x))) u) (Eq.symm (e15719 x z (x*y) y u)) (e16122 x z y u))
theorem e16124 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((b (x*y) (z*x))*y) u) = (K (y*(s (x*z) (y*x))) u) :=
  (e12526 (K ((b (x*y) (z*x))*y) u) (K ((b (x*y) (T (x*z) x))*y) u) (K (y*(s (x*z) (y*x))) u) (Eq.symm (e15716 (x*y) x z y u)) (e16123 x y (x*z) u))
theorem e16125 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x ((K (y*(s (z*u) (y*z))) w)*x)) = (K w ((b (z*y) (u*z))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (j*x))) (e16124 z y u w))) (e2831 x ((b (z*y) (u*z))*y) w))
theorem e16126 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b (y*z) (u*y))*z)) = (K x (z*(s (y*u) (z*y)))) :=
  (Eq.symm (e13653 (1:X) (z*(s (y*u) (z*y))) x (K x ((b (y*z) (u*y))*z)) (e16125 (1:X) z y u x)))
theorem e16127 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(s (z*(T u z)) (y*z)))) = (K x ((b (z*y) (z*u))*y)) :=
  (Eq.symm (e15701 x (z*y) u z y (K x (y*(s (z*(T u z)) (y*z)))) (e16126 x z y (T u z))))
theorem e16128 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b (y*z) (y*u))*z)) = (K x (z*(s (u*y) (z*y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (z*(s j (z*y))))) (e23 y u))) (e16127 x z y u)))
theorem e16129 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (y*(s z y)) u w)) = (K x (L (T z y) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (T j y) u w))) (e12465 y z))) (e15954 x (y*(s z y)) y u w)))
theorem e16130 [Identities X] (x y z u : X) : ((R (x*(K y x)) z u)*y) = (y*(R x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(R j z u))) (e2592 x y))) (e56 y (x*(K y x)) z u)))
theorem e16131 [Identities X] [FlexibleAll X] (x y : X) : ((b x y)*(K x y)) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e12514 x y))) (e2717 x y))
theorem e16132 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((s z u)*(K z w)))) = (K x (y*(s (T z w) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e15205 z w u))) (e11065 x y (s (T z w) u) w z))
theorem e16133 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(K z u))*(s z w))) = (K x (y*(s (T z u) w))) :=
  (Eq.symm (e12439 (K x (y*(s (T z u) w))) (K x (y*((s z w)*(K z u)))) (K x ((y*(K z u))*(s z w))) (Eq.symm (e16132 x y z w u)) (e14176 x y z u (s z w))))
theorem e16134 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((b y z)*(s (T y z) u))) = (K x ((s z y)*(s y u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(s y u)))) (e16131 y z))) (e16133 x (b y z) y z u)))
theorem e16135 [Identities X] (x y z : X) : ((b x y)*(T ((K x (b x y))*z) (b x y))) = ((s y x)*(T z (b x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (Eq.symm (e14749 x (b x y) z)))) (e12515 x y (T z (b x y))))
theorem e16136 [Identities X] (x y z : X) : (((K x (b x y))*z)*(b x y)) = ((s y x)*(T z (b x y))) :=
  (e12580 (b x y) ((K x (b x y))*z) ((s y x)*(T z (b x y))) (e16135 x y z))
theorem e16137 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (K y (b y z))) = u → (T x (K z y)) = u :=
  fun h1 => (e12993 x y z u (Eq.trans (congrArg (fun j : X => (T x j)) (Eq.symm (e12514 y z))) h1))
theorem e16138 [Identities X] (x y z : X) : ((K x y)*((z*(K y x))*x)) = ((T z (K x y))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e5593 x y z))) (e2890 x y (z*(K y x)))))
theorem e16139 [Identities X] (x y z : X) : ((K x y)*(z*(x*(K y x)))) = ((T z (K x y))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2468 z y x))) (e16138 x y z))
theorem e16140 [Identities X] (x y z : X) : ((T x (K (b y z) y))*(b y z)) = ((K (b y z) y)*(x*(s z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b y z) y)*(x*j))) (e2717 y z))) (e16139 (b y z) y x)))
theorem e16141 [Identities X] [FlexibleAll X] (x y z : X) : ((K (b x y) x)*(z*(s y x))) = ((T z (K y x))*(b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T z j)*(b x y))) (e12584 x y))) (e16140 z x y)))
theorem e16142 [Identities X] [FlexibleAll X] (x y z : X) : (((T x (K y z))*(b z y))*(K z (b z y))) = (T (x*(s y z)) (K z (b z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (b z y)))) (e16141 z y x))) (e2545 (b z y) z (x*(s y z))))
theorem e16143 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(s y z)) (K z (b z y))) = ((T x (K y z))*(s y z)) :=
  (Eq.symm (e12526 ((T x (K y z))*(s y z)) (((T x (K y z))*(b z y))*(K z (b z y))) (T (x*(s y z)) (K z (b z y))) (Eq.symm (e2803 (T x (K y z)) z y)) (e16142 x y z)))
theorem e16144 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(s y z)) (K y z)) = ((T x (K y z))*(s y z)) :=
  (e16137 (x*(s y z)) z y ((T x (K y z))*(s y z)) (e16143 x y z))
theorem e16145 [Identities X] (x y z u : X) : ((T x (K y z))*u) = ((T x (K z y))*u) :=
  (e20 (T x (K y z)) (T x (K z y)) u (e2623 x y z))
theorem e16146 [Identities X] (x y z : X) : ((K x y)*(z*(s (y*x) y))) = ((T z (K x y))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(z*j))) (Eq.symm (e2350 y x)))) (e16139 x y z))
theorem e16147 [Identities X] (x y z : X) : ((K (b x y) x)*(z*(s (x*(s y x)) x))) = ((T z (K (s y x) x))*(s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*(s (x*(s y x)) x)))) (e4081 y x))) (e16146 (s y x) x z))
theorem e16148 [Identities X] (x y z : X) : ((K (b x y) x)*(z*(s (x*(s y x)) x))) = ((T z (K (b x y) x))*(s y x)) :=
  (Eq.trans (e16147 x y z) (congrArg (fun j : X => ((T z j)*(s y x))) (e4081 y x)))
theorem e16149 [Identities X] (x y z : X) : ((K (b x y) x)*(z*(s (x*(s y x)) x))) = ((T z (K x (b x y)))*(s y x)) :=
  (Eq.symm (e12439 ((T z (K x (b x y)))*(s y x)) ((T z (K (b x y) x))*(s y x)) ((K (b x y) x)*(z*(s (x*(s y x)) x))) (e16145 z x (b x y) (s y x)) (e16148 x y z)))
theorem e16150 [Identities X] (x y z : X) : ((x*(T y z))*(a x (K y z) y)) = ((x*(K y z))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(a x (K y z) y))) (Eq.symm (e2563 y z)))) (e4587 x (K y z) y))
theorem e16151 [Identities X] (x y z : X) : (a x (K y z) y) = (1:X) :=
  (Eq.symm (e12426 (x*(T y z)) ((x*(K y z))*y) (a x (K y z) y) (Eq.symm (e2445 x y z)) (e16150 x y z)))
theorem e16152 [Identities X] [FlexibleAll X] (x y z : X) : (a x (K y z) z) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j z)) (e12487 z y))) (e16151 x z (b y (1:X))))
theorem e16153 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (K y (b z u)) (s u z)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (s u z))) (e4755 y u z))) (e16152 x (T y u) (s u z)))
theorem e16154 [Identities X] (x y : X) : ((K x (b x y))*(s y x)) = (s (x*(s y x)) x) :=
  (Eq.symm (Eq.trans (e6762 x (s y x)) (congrArg (fun j : X => (j*(s y x))) (e3189 x y))))
theorem e16155 [Identities X] (x y z : X) : (s ((x*(K y (b y z)))*(s z y)) (a x (K y (b y z)) (s z y))) = (x*(s (y*(s z y)) y)) :=
  (Eq.trans (e4623 x (K y (b y z)) (s z y)) (congrArg (fun j : X => (x*j)) (e16154 y z)))
theorem e16156 [Identities X] [FlexibleAll X] (x y z : X) : (s ((x*(K y (b y z)))*(s z y)) (1:X)) = (x*(s (y*(s z y)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*(K y (b y z)))*(s z y)) j)) (e16153 x y y z))) (e16155 x y z))
theorem e16157 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(K y (b y z)))*(s z y)) = (x*(s (y*(s z y)) y)) :=
  (e13731 ((x*(K y (b y z)))*(s z y)) (x*(s (y*(s z y)) y)) (e16156 x y z))
theorem e16158 [Identities X] (x y z : X) : ((K (b x y) x)*((z*(K x (b x y)))*(s y x))) = (((K x (b x y))*z)*(b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x y))) (e3616 z x (b x y)))) (e16140 (z*(K x (b x y))) x y)))
theorem e16159 [Identities X] [FlexibleAll X] (x y z : X) : ((K (b x y) x)*(z*(s (x*(s y x)) x))) = (((K x (b x y))*z)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x y) x)*j)) (e16157 z x y))) (e16158 x y z))
theorem e16160 [Identities X] [FlexibleAll X] (x y z : X) : ((T x (K y (b y z)))*(s z y)) = (((K y (b y z))*x)*(b y z)) :=
  (e12526 ((T x (K y (b y z)))*(s z y)) ((K (b y z) y)*(x*(s (y*(s z y)) y))) (((K y (b y z))*x)*(b y z)) (Eq.symm (e16149 y z x)) (e16159 y z x))
theorem e16161 [Identities X] [FlexibleAll X] (x y z : X) : (((K x (b x y))*z)*(b x y)) = ((T z (K y x))*(s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s y x))) (e13882 z x y))) (e16160 z x y)))
theorem e16162 [Identities X] [FlexibleAll X] (x y z : X) : (((K x (b x y))*z)*(b x y)) = (T (z*(s y x)) (K y x)) :=
  (Eq.symm (e12439 (T (z*(s y x)) (K y x)) ((T z (K y x))*(s y x)) (((K x (b x y))*z)*(b x y)) (e16144 z y x) (e16161 x y z)))
theorem e16163 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(s y z)) (K y z)) = ((s y z)*(T x (b z y))) :=
  (Eq.symm (e12526 ((s y z)*(T x (b z y))) (((K z (b z y))*x)*(b z y)) (T (x*(s y z)) (K y z)) (Eq.symm (e16136 z y x)) (e16162 z y x)))
theorem e16164 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(T (z*(K u w)) v5))) = (K x (y*((K u w)*(T z v5)))) :=
  (Eq.symm (e12439 (K x (y*((K u w)*(T z v5)))) (K x (y*((T z v5)*(K u w)))) (K x (y*(T (z*(K u w)) v5))) (e13829 x y u w (T z v5)) (e14318 x y z u w v5)))
theorem e16165 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (K y z))*(K z y)) = (b x (1:X)) :=
  (e2501 (b x (1:X)) y z (b x (K y z)) (e13812 x y z))
theorem e16166 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (y*((b z (K u w))*(K w u)))) = (T x (s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (Eq.symm (e16165 z u w)))) (e13924 x y z))
theorem e16167 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (((K y z)*u)*(T w u))) = (K x (w*(u*(K y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e14371 y z u w))) (e13830 x y z u w))
theorem e16168 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*((T z y)*(K u w)))) = (K x (z*(y*(K u w)))) :=
  (Eq.symm (e12526 (K x (z*(y*(K u w)))) (K x (((K u w)*y)*(T z y))) (K x (y*((T z y)*(K u w)))) (Eq.symm (e16167 x u w y z)) (e13846 x u w y (T z y))))
theorem e16169 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(T z u))*(T w (y*z)))) = (K x (w*((y*z)*(K z u)))) :=
  (Eq.symm (e12526 (K x (w*((y*z)*(K z u)))) (K x ((y*z)*((T w (y*z))*(K z u)))) (K x ((y*(T z u))*(T w (y*z)))) (Eq.symm (e16168 x (y*z) w z u)) (e14177 x y z (T w (y*z)) u)))
theorem e16170 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((y*(T z u))*(T w (y*z)))) = (K x (w*(y*(T z u)))) :=
  (Eq.trans (e16169 x y z u w) (congrArg (fun j : X => (K x (w*j))) (e2442 y z u)))
theorem e16171 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(T z ((s y (T u w))*u)))) = (K x (z*((s y (T u w))*(T u w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(T z ((s y (T u w))*u))))) (e17 y (T u w)))) (e16170 x (s y (T u w)) u w z))
theorem e16172 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(T z (y*(K u w))))) = (K x (z*((s y (T w u))*(T w u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(T z j)))) (e2709 y w u))) (e16171 x y z w u))
theorem e16173 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(T z (y*(K u w))))) = (K x (z*y)) :=
  (Eq.trans (e16172 x y z u w) (congrArg (fun j : X => (K x (z*j))) (e17 y (T w u))))
theorem e16174 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*z)*(T u (y*(z*(K w v5)))))) = (K x (u*(y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((y*z)*(T u j)))) (e12559 y z w v5))) (e16173 x (y*z) u w (L v5 z y)))
theorem e16175 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*(b z (K u w)))*(T v5 (s y z)))) = (K x (v5*(y*(b z (K u w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((y*(b z (K u w)))*j))) (e16166 v5 y z u w))) (e16174 x y (b z (K u w)) v5 w u))
theorem e16176 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*(b z (K u w)))*(T v5 (b z y)))) = (K x (v5*(y*(b z (K u w))))) :=
  (e12526 (K x ((y*(b z (K u w)))*(T v5 (b z y)))) (K x ((y*(b z (K u w)))*(T v5 (s y z)))) (K x (v5*(y*(b z (K u w))))) (Eq.symm (e15092 x (y*(b z (K u w))) v5 y z)) (e16175 x y z u w v5))
theorem e16177 [Identities X] (x y z u w v5 v6 : X) : (K x (y*((K z (T u w))*v5))) = v6 → (K x (y*((K z u)*v5))) = v6 :=
  fun h1 => (e13827 x y ((K z u)*v5) z u w v6 (Eq.trans (congrArg (fun j : X => (K x (y*j))) (e10989 z u v5 w)) h1))
theorem e16178 [Identities X] (x y z u w v5 v6 : X) : (K x (y*(z*(K u (T w v5))))) = v6 → (K x (y*((K u w)*z))) = v6 :=
  fun h1 => (e16177 x y u w v5 z v6 (Eq.trans (e13829 x y u (T w v5) z) h1))
theorem e16179 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*z)*(u*(K w (L v5 y z))))) = (K x ((((K w v5)*y)*z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*u))) (e13663 w v5 y z))) (e13846 x w (L v5 y z) (y*z) u)))
theorem e16180 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(z*(K u (L w v5 v6))))) = (K x (y*(z*(K u w)))) :=
  (Eq.symm (e12439 (K x (y*(z*(K u w)))) (K x ((K u w)*(y*z))) (K x (y*(z*(K u (L w v5 v6))))) (Eq.symm (e13845 x u w y z)) (e14274 x y z u w v5 v6)))
theorem e16181 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((((K y z)*u)*w)*v5)) = (K x ((u*w)*(v5*(K y z)))) :=
  (e12526 (K x ((((K y z)*u)*w)*v5)) (K x ((u*w)*(v5*(K y (L z u w))))) (K x ((u*w)*(v5*(K y z)))) (Eq.symm (e16179 x u w v5 y z)) (e16180 x (u*w) v5 y z u w))
theorem e16182 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(z*((K u w)*(b v5 (1:X)))))) = v6 → (K x (y*(z*(b v5 (K u w))))) = v6 :=
  fun h1 => (e14372 x y z (b v5 (K u w)) w u v6 (Eq.trans (congrArg (fun j : X => (K x (y*(z*j)))) (e15383 v5 u w)) h1))
theorem e16183 [Identities X] (x y z u w v5 : X) : (K x (y*((z*u)*(K w (L v5 z u))))) = (K x (y*(((K w v5)*z)*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*j))) (e13663 w v5 z u))) (e13829 x y w (L v5 z u) (z*u))))
theorem e16184 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(((K z u)*w)*v5))) = (K x (y*((w*v5)*(K z u)))) :=
  (e12526 (K x (y*(((K z u)*w)*v5))) (K x (y*((w*v5)*(K z (L u w v5))))) (K x (y*((w*v5)*(K z u)))) (Eq.symm (e16183 x y w v5 z u)) (e16180 x y (w*v5) z u w v5))
theorem e16185 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K y z)*(b (b u (1:X)) w))) = v5 → (K x (u*(w*(K y z)))) = v5 :=
  fun h1 => (e13384 x u (w*(K y z)) v5 (Eq.trans (e14520 x (b u (1:X)) w y z) h1))
theorem e16186 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K y z)*(b (b u (1:X)) (w*v5)))) = (K x (u*(w*((K y z)*v5)))) :=
  (Eq.symm (e13384 x u (w*((K y z)*v5)) (K x ((K y z)*(b (b u (1:X)) (w*v5)))) (e14524 x (b u (1:X)) w y z v5)))
theorem e16187 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*((z*u)*(K w v5)))) = (K x (y*(z*((K w v5)*u)))) :=
  (e16185 x w v5 y (z*u) (K x (y*(z*((K w v5)*u)))) (e16186 x w v5 y z u))
theorem e16188 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(((K z u)*w)*v5))) = (K x (y*(w*((K z u)*v5)))) :=
  (e12526 (K x (y*(((K z u)*w)*v5))) (K x (y*((w*v5)*(K z u)))) (K x (y*(w*((K z u)*v5)))) (e16184 x y z u w v5) (e16187 x y w v5 z u))
theorem e16189 [Identities X] (x y z u : X) : ((T x y)*(K z (T u (x*y)))) = (T ((K z u)*x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*x) y)) (e3181 z u (x*y)))) (e13888 z (T u (x*y)) x y)))
theorem e16190 [Identities X] (x y z u w v5 v6 : X) : (K x (y*(z*(T ((K u w)*v5) v6)))) = (K x (y*(z*((T v5 v6)*(K u w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (y*(z*j)))) (e16189 v5 v6 u w))) (e14314 x y z (T v5 v6) u w (v5*v6)))
theorem e16191 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b y ((K z u)*w))) = (T x (b y (w*(K z u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e13823 y (K z u) w))) (e10932 x (b y ((K z u)*w)) w z u)))
theorem e16192 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b y (z*(K u w)))) = (T x ((K u w)*(b y z))) :=
  (e12526 (T x (b y (z*(K u w)))) (T x (b y ((K u w)*z))) (T x ((K u w)*(b y z))) (Eq.symm (e16191 x y u w z)) (e14109 x y u w z))
theorem e16193 [Identities X] (x y z : X) : (T x (y*(b z (1:X)))) = (x*(K x (s y z))) :=
  (Eq.trans (e2349 x (y*(b z (1:X)))) (congrArg (fun j : X => (x*j)) (e11556 x y z)))
theorem e16194 [Identities X] (x y z u : X) : (T x (y*(b z (1:X)))) = u → (T x (s y z)) = u :=
  fun h1 => (e12992 x (s y z) u (Eq.trans (Eq.symm (e16193 x y z)) h1))
theorem e16195 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (y*(b z (a u w u)))) = v5 → (T x (s y z)) = v5 :=
  fun h1 => (e16194 x y z v5 (Eq.trans (congrArg (fun j : X => (T x (y*(b z j)))) (Eq.symm (e12572 u w))) h1))
theorem e16196 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (y*(b z (a u w u)))) = (T x (s y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*(b z j)))) (Eq.symm (e12572 u w)))) (e13924 x y z))
theorem e16197 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((b y (a z u z))*w)) = (T x (b y w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((b y j)*w))) (Eq.symm (e12572 z u)))) (e14155 x y w))
theorem e16198 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (T x (((K y (T z (u*(b w (a v5 v6 v5)))))*u)*(b w (a v5 v6 v5)))) = (T x (b w ((T u (b w (a v5 v6 v5)))*(K y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e13887 y z u (b w (a v5 v6 v5)))))) (e16197 x w v5 v6 ((T u (b w (a v5 v6 v5)))*(K y z))))
theorem e16199 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (T x (((K y (T z (s u w)))*u)*(b w (a v5 v6 v5)))) = (T x (b w ((T u (b w (a v5 v6 v5)))*(K y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (((K y j)*u)*(b w (a v5 v6 v5))))) (e16196 z u w v5 v6))) (e16198 x y z u w v5 v6))
theorem e16200 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (T x (((K y (T z (b u w)))*w)*(b u (a v5 v6 v5)))) = (T x (b u ((T w (b u (a v5 v6 v5)))*(K y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((j*w)*(b u (a v5 v6 v5))))) (e11497 y z w u))) (e16199 x y z w u v5 v6))
theorem e16201 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (T x (b y ((T z (b y (a u w u)))*(K v5 v6)))) = (T x (s ((K v5 (T v6 (b y z)))*z) y)) :=
  (Eq.symm (e16195 x ((K v5 (T v6 (b y z)))*z) y u w (T x (b y ((T z (b y (a u w u)))*(K v5 v6)))) (e16200 x v5 v6 y z u w)))
theorem e16202 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (T x (b y ((T z (b y (a u w u)))*(K v5 v6)))) = (T x (s z ((K (T v6 (b y z)) v5)*y))) :=
  (e12526 (T x (b y ((T z (b y (a u w u)))*(K v5 v6)))) (T x (s ((K v5 (T v6 (b y z)))*z) y)) (T x (s z ((K (T v6 (b y z)) v5)*y))) (e16201 x y z u w v5 v6) (e13947 x v5 (T v6 (b y z)) z y))
theorem e16203 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (T x (b y ((T z (b y (a u w u)))*(K v5 v6)))) = (T x (s z ((K v6 (T v5 (b y z)))*y))) :=
  (Eq.trans (e16202 x y z u w v5 v6) (congrArg (fun j : X => (T x (s z (j*y)))) (e2562 v6 (b y z) v5)))
theorem e16204 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b y ((T z (b y (1:X)))*(K u w)))) = (T x (s z ((K w (T u (b y z)))*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b y ((T z (b y j))*(K u w))))) (e12572 (1:X) (1:X)))) (e16203 x y z (1:X) (1:X) u w))
theorem e16205 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (s y ((K z (T u (b w y)))*w))) = (T x ((K u z)*(b w (T y (b w (1:X)))))) :=
  (Eq.symm (e12526 (T x ((K u z)*(b w (T y (b w (1:X)))))) (T x (b w ((T y (b w (1:X)))*(K u z)))) (T x (s y ((K z (T u (b w y)))*w))) (Eq.symm (e16192 x w (T y (b w (1:X))) u z)) (e16204 x w y u z)))
theorem e16206 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((K y z)*(b u (T w (b u (1:X)))))) = (T x (w*(s (K (T y (b u w)) z) u))) :=
  (Eq.symm (e12526 (T x (w*(s (K (T y (b u w)) z) u))) (T x (s w ((K z (T y (b u w)))*u))) (T x ((K y z)*(b u (T w (b u (1:X)))))) (Eq.symm (e15393 x w z (T y (b u w)) u)) (e16205 x w z y u)))
theorem e16207 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((K y z)*(b u (T w (b u (1:X)))))) = (T x (w*(s (K y (T z (b u w))) u))) :=
  (Eq.trans (e16206 x y z u w) (congrArg (fun j : X => (T x (w*(s j u)))) (e2562 y (b u w) z)))
theorem e16208 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((K y z)*(b u (T w (b u (1:X)))))) = (T x (w*(b u (K y (T z (b u w)))))) :=
  (Eq.symm (e12439 (T x (w*(b u (K y (T z (b u w)))))) (T x (w*(s (K y (T z (b u w))) u))) (T x ((K y z)*(b u (T w (b u (1:X)))))) (Eq.symm (e15392 x w y (T z (b u w)) u)) (e16207 x y z u w)))
theorem e16209 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((K y z)*(b u (T w (b u (1:X)))))) = (T x (w*(b u (K y z)))) :=
  (Eq.symm (e12439 (T x (w*(b u (K y z)))) (T x (w*(b u (K y (T z (b u w)))))) (T x ((K y z)*(b u (T w (b u (1:X)))))) (Eq.symm (e15373 x w u y z (b u w))) (e16208 x y z u w)))
theorem e16210 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((T y (b z ((T u (b z (1:X)))*(K w v5))))*((b z (1:X))*((T u (b z (1:X)))*(K w v5))))) = (K x ((((K w (T v5 (u*(b z (1:X)))))*u)*(b z (1:X)))*y)) :=
  (Eq.trans (e15738 x y z ((T u (b z (1:X)))*(K w v5))) (congrArg (fun j : X => (K x (j*y))) (Eq.symm (e13887 w v5 u (b z (1:X))))))
theorem e16211 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((T y ((K z u)*(b w (T v5 (b w (1:X))))))*((b w (1:X))*((T v5 (b w (1:X)))*(K z u))))) = (K x ((((K z (T u (v5*(b w (1:X)))))*v5)*(b w (1:X)))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*((b w (1:X))*((T v5 (b w (1:X)))*(K z u)))))) (e16192 y w (T v5 (b w (1:X))) z u))) (e16210 x y w v5 z u))
theorem e16212 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((T y (z*(b u (K w v5))))*((b u (1:X))*((T z (b u (1:X)))*(K w v5))))) = (K x ((((K w (T v5 (z*(b u (1:X)))))*z)*(b u (1:X)))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*((b u (1:X))*((T z (b u (1:X)))*(K w v5)))))) (e16209 y w v5 u z))) (e16211 x y w v5 u z))
theorem e16213 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((T y (z*(b u (K w v5))))*((b u (1:X))*(T ((K w v5)*z) (b u (1:X)))))) = (K x ((((K w (T v5 (z*(b u (1:X)))))*z)*(b u (1:X)))*y)) :=
  (e12526 (K x ((T y (z*(b u (K w v5))))*((b u (1:X))*(T ((K w v5)*z) (b u (1:X)))))) (K x ((T y (z*(b u (K w v5))))*((b u (1:X))*((T z (b u (1:X)))*(K w v5))))) (K x ((((K w (T v5 (z*(b u (1:X)))))*z)*(b u (1:X)))*y)) (e16190 x (T y (z*(b u (K w v5)))) (b u (1:X)) w v5 z (b u (1:X))) (e16212 x y z u w v5))
theorem e16214 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((T y (z*(b u (K w v5))))*(((K w v5)*z)*(b u (1:X))))) = (K x ((((K w (T v5 (z*(b u (1:X)))))*z)*(b u (1:X)))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((T y (z*(b u (K w v5))))*j))) (e23 (b u (1:X)) ((K w v5)*z)))) (e16213 x y z u w v5))
theorem e16215 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((T y (z*(b u (K w v5))))*(z*((K w v5)*(b u (1:X)))))) = (K x ((((K w (T v5 (z*(b u (1:X)))))*z)*(b u (1:X)))*y)) :=
  (e12526 (K x ((T y (z*(b u (K w v5))))*(z*((K w v5)*(b u (1:X)))))) (K x ((T y (z*(b u (K w v5))))*(((K w v5)*z)*(b u (1:X))))) (K x ((((K w (T v5 (z*(b u (1:X)))))*z)*(b u (1:X)))*y)) (Eq.symm (e16188 x (T y (z*(b u (K w v5)))) w v5 z (b u (1:X)))) (e16214 x y z u w v5))
theorem e16216 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((T y (z*(b u (K w v5))))*(z*(b u (K w v5))))) = (K x ((((K w (T v5 (z*(b u (1:X)))))*z)*(b u (1:X)))*y)) :=
  (e16182 x (T y (z*(b u (K w v5)))) z w v5 u (K x ((((K w (T v5 (z*(b u (1:X)))))*z)*(b u (1:X)))*y)) (e16215 x y z u w v5))
theorem e16217 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((((K y (T z (u*(b w (1:X)))))*u)*(b w (1:X)))*v5)) = (K x ((u*(b w (K y z)))*v5)) :=
  (Eq.symm (e14173 x v5 (u*(b w (K y z))) (K x ((((K y (T z (u*(b w (1:X)))))*u)*(b w (1:X)))*v5)) (e16216 x v5 u w y z)))
theorem e16218 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((((K y (T z (s u w)))*u)*(b w (1:X)))*v5)) = (K x ((u*(b w (K y z)))*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((((K y j)*u)*(b w (1:X)))*v5))) (e13924 z u w))) (e16217 x y z u w v5))
theorem e16219 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((((K y (T z (b u w)))*w)*(b u (1:X)))*v5)) = (K x ((w*(b u (K y z)))*v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (((j*w)*(b u (1:X)))*v5))) (e11497 y z w u))) (e16218 x y z w u v5))
theorem e16220 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*(b z (1:X)))*(u*(K w (T v5 (b z y)))))) = (K x ((y*(b z (K w v5)))*u)) :=
  (e12526 (K x ((y*(b z (1:X)))*(u*(K w (T v5 (b z y)))))) (K x ((((K w (T v5 (b z y)))*y)*(b z (1:X)))*u)) (K x ((y*(b z (K w v5)))*u)) (Eq.symm (e16181 x w (T v5 (b z y)) y (b z (1:X)) u)) (e16219 x w v5 z y u))
theorem e16221 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*(b z (1:X)))*((K u w)*v5))) = (K x ((y*(b z (K u w)))*v5)) :=
  (e16178 x (y*(b z (1:X))) v5 u w (b z y) (K x ((y*(b z (K u w)))*v5)) (e16220 x y z v5 u w))
theorem e16222 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*(b z (K u w)))*v5)) = (K x ((s y z)*((K u w)*v5))) :=
  (e12526 (K x ((y*(b z (K u w)))*v5)) (K x ((y*(b z (1:X)))*((K u w)*v5))) (K x ((s y z)*((K u w)*v5))) (Eq.symm (e16221 x y z u w v5)) (e14827 x y z ((K u w)*v5)))
theorem e16223 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((s y z)*((K u w)*(T v5 (b z y))))) = (K x (v5*(y*(b z (K u w))))) :=
  (Eq.symm (e12526 (K x (v5*(y*(b z (K u w))))) (K x ((y*(b z (K u w)))*(T v5 (b z y)))) (K x ((s y z)*((K u w)*(T v5 (b z y))))) (Eq.symm (e16176 x y z u w v5)) (e16222 x y z u w (T v5 (b z y)))))
theorem e16224 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((s y z)*(T (u*(K w v5)) (b z y)))) = (K x (u*(y*(b z (K w v5))))) :=
  (e12526 (K x ((s y z)*(T (u*(K w v5)) (b z y)))) (K x ((s y z)*((K w v5)*(T u (b z y))))) (K x (u*(y*(b z (K w v5))))) (e16164 x (s y z) u w v5 (b z y)) (e16223 x y z w v5 u))
theorem e16225 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (T ((y*(K z u))*(s w v5)) (K w v5))) = (K x (y*(w*(b v5 (K z u))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e16163 (y*(K z u)) w v5)))) (e16224 x w v5 y z u))
theorem e16226 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*(K z u))*(s w v5))) = (K x (y*(w*(b v5 (K z u))))) :=
  (e13993 x ((y*(K z u))*(s w v5)) w v5 (K x (y*(w*(b v5 (K z u))))) (e16225 x y z u w v5))
theorem e16227 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((y*(K z u))*(s z w))) = v5 → (K x (y*(s (T z u) w))) = v5 :=
  fun h1 => (e15206 x y z w u v5 (Eq.trans (Eq.symm (e14176 x y z u (s z w))) h1))
theorem e16228 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (y*(z*(b u (K z w))))) = v5 → (K x (y*(s (T z w) u))) = v5 :=
  fun h1 => (e16227 x y z w u v5 (Eq.trans (e16226 x y z w z u) h1))
theorem e16229 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (K x (y*(z*(s (K u w) v5)))) = v6 → (K x (y*(z*(b v5 (K u w))))) = v6 :=
  fun h1 => (e16182 x y z u w v5 v6 (Eq.trans (congrArg (fun j : X => (K x (y*(z*j)))) (e13365 u w v5)) h1))
theorem e16230 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (T (z*(s (s z u) z)) (T z (b u (1:X)))))) = (K x (b y (b u (T z (b u (1:X)))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (b j (T z (b u (1:X))))))) (e14992 z u))) (e14923 x y (z*(s (s z u) z)) (T z (b u (1:X))))))
theorem e16231 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (T (z*(s (s z u) z)) z))) = (K x (b y (b u (T z (b u (1:X)))))) :=
  (Eq.symm (e12526 (K x (b y (b u (T z (b u (1:X)))))) (K x (b y (T (z*(s (s z u) z)) (T z (b u (1:X)))))) (K x (b y (T (z*(s (s z u) z)) z))) (Eq.symm (e16230 x y z u)) (e14163 x y (z*(s (s z u) z)) z (b u (1:X)))))
theorem e16232 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (b z (T u (b z (1:X)))))) = (K x (b y (s u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e12465 u (s u z)))) (e16231 x y u z)))
theorem e16233 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y ((b z y)*(T u (b (b y z) (1:X)))))) = (K x (b y (s u (b y z)))) :=
  (Eq.symm (e12526 (K x (b y (s u (b y z)))) (K x (b y (b (b y z) (T u (b (b y z) (1:X)))))) (K x (b y ((b z y)*(T u (b (b y z) (1:X)))))) (Eq.symm (e16232 x y (b y z) u)) (e15908 x y z (T u (b (b y z) (1:X))))))
theorem e16234 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y ((b z y)*(T u (b z y))))) = (K x (b y (s u (b y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y ((b z y)*j)))) (e2628 u y z))) (e16233 x y z u))
theorem e16235 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (s z (b y u)))) = (K x (b y (z*(b u y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e23 (b u y) z))) (e16234 x y u z)))
theorem e16236 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b ((b (y*z) y)*(T u (b z (1:X)))) y)) = (K x (b (s u z) y)) :=
  (Eq.trans (e15938 x y z (T u (b z (1:X)))) (congrArg (fun j : X => (K x (b j y))) (e13863 z u)))
theorem e16237 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (y*(b (z*u) z)) z)) = (K x (b (s y u) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j z))) (e2626 z u y))) (e16236 x z u y))
theorem e16238 [Identities X] (x y z u : X) : (K x (b (T (y*z) z) u)) = (K x (b ((T y z)*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (T j z) u))) (e23 z y))) (e10756 x z (T y z) u))
theorem e16239 [Identities X] (x y z u : X) : (K x (b ((T y z)*z) u)) = (K x (b (z*y) u)) :=
  (e12526 (K x (b ((T y z)*z) u)) (K x (b (T (y*z) z) u)) (K x (b (z*y) u)) (Eq.symm (e16238 x y z u)) (e10620 x y z u))
theorem e16240 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((K y z)*(b (u*(b z y)) w))) = (K x (b (u*(s y z)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (u*j) w))) (e16131 z y))) (e14583 x u (b z y) z y w)))
theorem e16241 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K y z)*(b (u*(b w z)) v5))) = (K x (b (u*(b w (T z y))) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x ((K y z)*(b (u*j) v5)))) (e12937 w z y))) (e14567 x y z u (b w (T z y)) v5))
theorem e16242 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x ((K y z)*(b (u*(b w y)) v5))) = (K x (b (u*(b w (T y z))) v5)) :=
  (e13436 x z y (b (u*(b w y)) v5) (K x (b (u*(b w (T y z))) v5)) (e16241 x z y u w v5))
theorem e16243 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (y*(b z (T u z))) w)) = (K x (b (y*(s u z)) w)) :=
  (Eq.symm (e12526 (K x (b (y*(s u z)) w)) (K x ((K u z)*(b (y*(b z u)) w))) (K x (b (y*(b z (T u z))) w)) (Eq.symm (e16240 x u z y w)) (e16242 x u z y z w)))
theorem e16244 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b ((T y (b z (T u z)))*(s u z)) w)) = (K x (b ((b z (T u z))*y) w)) :=
  (Eq.symm (e12526 (K x (b ((b z (T u z))*y) w)) (K x (b ((T y (b z (T u z)))*(b z (T u z))) w)) (K x (b ((T y (b z (T u z)))*(s u z)) w)) (Eq.symm (e16239 x y (b z (T u z)) w)) (e16243 x (T y (b z (T u z))) z u w)))
theorem e16245 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b ((T y (s z u))*(s z u)) w)) = (K x (b ((b u (T z u))*y) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (j*(s z u)) w))) (e10716 y u z))) (e16244 x y u z w))
theorem e16246 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b ((b y (T z y))*u) w)) = (K x (b ((s z y)*u) w)) :=
  (Eq.symm (e12526 (K x (b ((s z y)*u) w)) (K x (b ((T u (s z y))*(s z y)) w)) (K x (b ((b y (T z y))*u) w)) (Eq.symm (e16239 x u (s z y) w)) (e16245 x u z y w)))
theorem e16247 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b ((b (T y z) z)*u) w)) = (K x (b ((s z y)*u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (j*u) w))) (Eq.symm (e3836 y z)))) (e16246 x y z u w))
theorem e16248 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (s (b (T y z) z) u) w)) = (K x (b ((s z y)*(b (w*u) w)) w)) :=
  (Eq.symm (e12526 (K x (b ((s z y)*(b (w*u) w)) w)) (K x (b ((b (T y z) z)*(b (w*u) w)) w)) (K x (b (s (b (T y z) z) u) w)) (Eq.symm (e16247 x y z (b (w*u) w) w)) (e16237 x (b (T y z) z) w u)))
theorem e16249 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (s (b (T y z) z) u) w)) = (K x (b (s (s z y) u) w)) :=
  (Eq.symm (e12439 (K x (b (s (s z y) u) w)) (K x (b ((s z y)*(b (w*u) w)) w)) (K x (b (s (b (T y z) z) u) w)) (Eq.symm (e16237 x (s z y) w u)) (e16248 x y z u w)))
theorem e16250 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y ((s y (b (y*z) y))*u))) = (K x (b (s (b (T u y) y) z) y)) :=
  (Eq.symm (e12526 (K x (b (s (b (T u y) y) z) y)) (K x (b ((s y u)*(b (y*z) y)) y)) (K x (b y ((s y (b (y*z) y))*u))) (e16248 x u y z y) (e16008 x y u (b (y*z) y))))
theorem e16251 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (s (b (T y z) z) u) z)) = (K x (b z ((z*u)*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b z (j*y)))) (e165 z (z*u)))) (e16250 x z u y)))
theorem e16252 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (s (s y z) u) y)) = (K x (b y ((y*u)*z))) :=
  (e12526 (K x (b (s (s y z) u) y)) (K x (b (s (b (T z y) y) u) y)) (K x (b y ((y*u)*z))) (Eq.symm (e16249 x z y u y)) (e16251 x z y u))
theorem e16253 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y ((y*z)*(b u y)))) = (K x (b (s u z) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (s j z) y))) (e165 y u))) (e16252 x y (b u y) z)))
theorem e16254 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (s (y*z) (b y u)))) = (K x (b (s u z) y)) :=
  (e12526 (K x (b y (s (y*z) (b y u)))) (K x (b y ((y*z)*(b u y)))) (K x (b (s u z) y)) (e16235 x y (y*z) u) (e16253 x y z u))
theorem e16255 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (s (y*z) u) y)) = (K x (b y (s (y*u) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (s (y*u) j)))) (e9 y z))) (e16254 x y u (y*z))))
theorem e16256 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (s (y*z) u))) = (K x ((s z (y*u))*y)) :=
  (e12526 (K x (b y (s (y*z) u))) (K x (b (s (y*u) z) y)) (K x ((s z (y*u))*y)) (Eq.symm (e16255 x y u z)) (e15217 x (y*u) z y))
theorem e16257 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (z*(s (1:X) u)))) = (K x (b y (z*(b u (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e15265 x z u))) (e2895 x y (b x (1:X)) (z*(b u (1:X)))))
theorem e16258 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K (b y (b z (1:X))) u)) = (K x (K (z*y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12534 u y z))) (e3184 x u (b y (b z (1:X))))))
theorem e16259 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (1:X)) (K y z)) = u → (K x (K y z)) = u :=
  fun h1 => (e12815 (K y z) x u (Eq.trans (e3652 y z (b x (1:X))) h1))
theorem e16260 [FlexibleAll X] (x y z : X) : (R x y x) = (L x z x) :=
  (e12439 (R x y x) x (L x z x) (e12637 x y) (e12457 x z))
theorem e16261 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y z y)) = u → (K x y) = u :=
  fun h1 => (e13649 x y (1:X) u (Eq.trans (congrArg (fun j : X => (K x j)) (e16260 y (1:X) z)) h1))
theorem e16262 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (b (b z (1:X)) u))) = w → (K x (K y (z*u))) = w :=
  fun h1 => (e16261 x (K y (z*u)) (b (K y (z*u)) (1:X)) w (Eq.trans (congrArg (fun j : X => (K x j)) (e13383 y z u (K y (z*u)))) h1))
theorem e16263 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b (x*y) z) (K u (b (b y (b x z)) w))) = (K w (K (b y (b x z)) u)) :=
  (Eq.symm (e12439 (K w (K (b y (b x z)) u)) (K (b y (b x z)) (K (b (b y (b x z)) w) u)) (K (b (x*y) z) (K u (b (b y (b x z)) w))) (Eq.symm (e13745 (b y (b x z)) w u)) (e14937 x y z u (b (b y (b x z)) w))))
theorem e16264 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b (x*y) z) (K u (b (b x z) (y*w)))) = (K w (K (b y (b x z)) u)) :=
  (e14953 (b (x*y) z) u y (b x z) w (K w (K (b y (b x z)) u)) (e16263 x y z u w))
theorem e16265 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b (x*y) (1:X)) (K z (x*(y*u)))) = (K u (K (b y (b x (1:X))) z)) :=
  (e16262 (b (x*y) (1:X)) z x (y*u) (K u (K (b y (b x (1:X))) z)) (e16264 x y (1:X) z u))
theorem e16266 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*y) (K z (x*(y*u)))) = (K u (K (b y (b x (1:X))) z)) :=
  (e16259 (x*y) z (x*(y*u)) (K u (K (b y (b x (1:X))) z)) (e16265 x y z u))
theorem e16267 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*y) (K z (x*(y*u)))) = (K u (K (x*y) z)) :=
  (Eq.symm (e12439 (K u (K (x*y) z)) (K u (K (b y (b x (1:X))) z)) (K (x*y) (K z (x*(y*u)))) (Eq.symm (e16258 u y x z)) (e16266 x y z u)))
theorem e16268 [Identities X] (x y z : X) : (K x (b (T x y) z)) = (K x (b x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2705 x y z))) (e12979 x y (b (T x y) z))))
theorem e16269 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b (T x y) z)) = (K x z) :=
  (Eq.symm (e12439 (K x z) (K x (b x z)) (K x (b (T x y) z)) (Eq.symm (e12514 x z)) (e16268 x y z)))
theorem e16270 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K y (b (T y z) u))) = (K u (K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e16269 y z u)))) (e2585 x y u))
theorem e16271 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K y (b (T x z) u))) = (K u (K x y)) :=
  (e13501 y x (b (T x z) u) (K u (K x y)) (e16270 y x z u))
theorem e16272 [Identities X] (x y z u : X) : (K (K x y) z) = u → (K x (K y z)) = u :=
  fun h1 => (e13516 z y x u (Eq.trans (Eq.symm (e2541 x y z)) h1))
theorem e16273 [Identities X] (x y z : X) : (K (b x y) (b (b x y) z)) = (K (b x y) (b y (x*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x y) j)) (e215 x y z))) (e3020 (b x y) (b (b x y) z) x)))
theorem e16274 [Identities X] (x y z u : X) : (K (b x (y*(T (b y x) z))) (b (y*(T (b y x) z)) (x*u))) = (K (K (b y x) z) (b (b x (y*(T (b y x) z))) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b (b x (y*(T (b y x) z))) u))) (e2503 x y z))) (e16273 x (y*(T (b y x) z)) u)))
theorem e16275 [Identities X] (x y z u : X) : (K (b x (y*(T (b y x) z))) (b (y*(T (b y x) z)) (x*u))) = (K (K (b y x) z) (b (K (b y x) z) u)) :=
  (Eq.trans (e16274 x y z u) (congrArg (fun j : X => (K (K (b y x) z) (b j u))) (e2503 x y z)))
theorem e16276 [Identities X] (x y z u : X) : (K (b x (y*(T (b y x) z))) (b (y*(T (b y x) z)) (x*u))) = (K (K (b y x) z) ((K z (b y x))*u)) :=
  (Eq.trans (e16275 x y z u) (congrArg (fun j : X => (K (K (b y x) z) j)) (e2524 (b y x) z u)))
theorem e16277 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K y z)) = u → (K (K z y) x) = u :=
  fun h1 => (e12815 x (K z y) u (Eq.trans (congrArg (fun j : X => (K x j)) (e2399 z y)) h1))
theorem e16278 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K y z)) = u → (K (K y z) x) = u :=
  fun h1 => (e16277 x z y u (Eq.trans (e3184 x z y) h1))
theorem e16279 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (K x y) ((K z u)*w)) = (K w (K x y)) :=
  (e16278 ((K z u)*w) x y (K w (K x y)) (e13475 z u w x y))
theorem e16280 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (y*(T (b y x) z))) (b (y*(T (b y x) z)) (x*u))) = (K u (K (b y x) z)) :=
  (e12526 (K (b x (y*(T (b y x) z))) (b (y*(T (b y x) z)) (x*u))) (K (K (b y x) z) ((K z (b y x))*u)) (K u (K (b y x) z)) (e16276 x y z u) (e16279 (b y x) z z (b y x) u))
theorem e16281 [Identities X] [FlexibleAll X] (x y z u : X) : (K (K (b x y) z) (b (x*(T (b x y) z)) (y*u))) = (K u (K (b x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b (x*(T (b x y) z)) (y*u)))) (e2503 y x z))) (e16280 y x z u))
theorem e16282 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x y) (K z (b (x*(T (b x y) z)) (y*u)))) = (K u (K (b x y) z)) :=
  (e16272 (b x y) z (b (x*(T (b x y) z)) (y*u)) (K u (K (b x y) z)) (e16281 x y z u))
theorem e16283 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K y (b (z*u) w))) = (K x (K y (b u (b z w)))) :=
  (e12526 (K x (K y (b (z*u) w))) (K (b u (b z w)) (K x (L y w z))) (K x (K y (b u (b z w)))) (Eq.symm (e13556 u z w x y)) (e13577 (b u (b z w)) x y w z))
theorem e16284 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x y) (K z (b (T (b x y) z) (b x (y*u))))) = (K u (K (b x y) z)) :=
  (Eq.symm (e12526 (K u (K (b x y) z)) (K (b x y) (K z (b (x*(T (b x y) z)) (y*u)))) (K (b x y) (K z (b (T (b x y) z) (b x (y*u))))) (Eq.symm (e16282 x y z u)) (e16283 (b x y) z x (T (b x y) z) (y*u))))
theorem e16285 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (y*z)) (K (b x y) u)) = (K z (K (b x y) u)) :=
  (e12526 (K (b x (y*z)) (K (b x y) u)) (K (b x y) (K u (b (T (b x y) u) (b x (y*z))))) (K z (K (b x y) u)) (Eq.symm (e16271 (b x y) u u (b x (y*z)))) (e16284 x y u z))
theorem e16286 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x y) (K (b x (y*z)) u)) = (K z (K (b x y) u)) :=
  (e13501 (b x (y*z)) (b x y) u (K z (K (b x y) u)) (e16285 x y z u))
theorem e16287 [Identities X] (x y z u : X) : (b x (T x (K y z))) = u → (K y (K z x)) = u :=
  fun h1 => (e12442 x (K y (K z x)) u (Eq.trans (congrArg (fun j : X => (b x j)) (e2622 x y z)) h1))
theorem e16288 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K (b y (b x z)) u)) = w → (K (b y z) (K x u)) = w :=
  fun h1 => (e16287 u (b y z) x w (Eq.trans (Eq.symm (e14958 x y z u)) h1))
theorem e16289 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (K (b (y*z) u) w)) = v5 → (K x (K (b z (b y u)) w)) = v5 :=
  fun h1 => (e14952 x (b z (b y u)) w z y v5 (Eq.trans (congrArg (fun j : X => (K x j)) (e14935 z y u w)) h1))
theorem e16290 [Identities X] (x y z : X) : ((K x (K y z))*(K x z)) = (T (K x z) y) :=
  (Eq.symm (e12439 (T (K x z) y) (K x (T z y)) ((K x (K y z))*(K x z)) (Eq.symm (e2558 x z y)) (e10997 x y z)))
theorem e16291 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y z))*(K x (L z u w))) = (T (K x (L z u w)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (L z u w)))) (e13578 x y z u w))) (e16290 x y (L z u w)))
theorem e16292 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y z))*(K z (L x u w))) = (T (K z (L x u w)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (L x u w)))) (e2585 z y x))) (e16291 z y x u w))
theorem e16293 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T (K x (T (L (T y z) u w) z)) v5) = ((K y (K v5 x))*(K x (L y u w))) :=
  (Eq.symm (Eq.trans (e16292 y v5 x u w) (congrArg (fun j : X => (T j v5)) (Eq.symm (e13883 x y z u w)))))
theorem e16294 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y z))*(K z (L x u w))) = (K z (L (T x y) u w)) :=
  (Eq.symm (e13931 z (L (T x y) u w) y ((K x (K y z))*(K z (L x u w))) (e16293 z x y u w y)))
theorem e16295 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y z))*(K z (L y u w))) = (K z (L (T y x) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (L y u w)))) (e2620 y x z))) (e16294 y x z u w))
theorem e16296 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K y z))*(K y (L z u w))) = (K y (L (T z x) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (L z u w)))) (Eq.symm (e2590 x y z)))) (e16294 z x y u w))
theorem e16297 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K (x*y) (K x z))*(K x (L z u w))) = (K x (L (T z y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (L z u w)))) (Eq.symm (e3193 x y z)))) (e16296 y x z u w))
theorem e16298 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x (K (x*y) z))*(K x (L z u w))) = (K x (L (T z y) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (L z u w)))) (e2620 (x*y) x z))) (e16297 x y z u w))
theorem e16299 [Identities X] [FlexibleAll X] (x y z : X) : (K x (K (x*y) z)) = (K y (K z x)) :=
  (Eq.symm (e12612 (K y (K z x)) (K x (L z (1:X) (1:X))) (K x (L (T z y) (1:X) (1:X))) (K x (K (x*y) z)) (e16295 y z x (1:X) (1:X)) (e16298 x y z (1:X) (1:X))))
theorem e16300 [Identities X] (x y z u w : X) : (K x (K y (z*u))) = w → (K x (K (u*z) y)) = w :=
  fun h1 => (e13335 x y (u*z) w (Eq.trans (e10846 x y u z) h1))
theorem e16301 [Identities X] (x y z u w : X) : (K x (K ((y*z)*u) w)) = (K x (K w (u*(z*y)))) :=
  (e16300 x w u (y*z) (K x (K w (u*(z*y)))) (e12260 x w u y z))
theorem e16302 [Identities X] (x y z u w : X) : (K x (K (y*z) u)) = w → (K x (K u (z*y))) = w :=
  fun h1 => (e13335 x (z*y) u w (Eq.trans (e11807 x z y u) h1))
theorem e16303 [Identities X] (x y z u w v5 : X) : (K x (K y (z*(u*w)))) = v5 → (K x (K y (z*(w*u)))) = v5 :=
  fun h1 => (e16302 x (w*u) z y v5 (Eq.trans (e16301 x w u z y) h1))
theorem e16304 [Identities X] (x y z u w v5 : X) : (K x (K ((y*z)*u) w)) = v5 → (K x (K w (u*(z*y)))) = v5 :=
  fun h1 => (e16303 x w u y z v5 (Eq.trans (Eq.symm (e13529 x (y*z) u w)) h1))
theorem e16305 [Identities X] (x y : X) : (L x y (1:X)) = (s x (1:X)) :=
  (e12467 (s x (1:X)) x (L x y (1:X)) (e50 x) (e12848 x y))
theorem e16306 [Identities X] (x y z : X) : (L x y (1:X)) = z → z = x :=
  fun h1 => (e12451 x z (Eq.trans (Eq.symm (e16305 x y)) h1))
theorem e16307 [Identities X] (x y z u : X) : (K ((K x y)*z) x) = u → (K z x) = u :=
  fun h1 => (Eq.symm (e16306 (K z x) ((K x y)*z) u (Eq.trans (e2805 z x y (1:X)) h1)))
theorem e16308 [Identities X] (x y z : X) : (K (x*y) x) = z → (K (y*x) x) = z :=
  fun h1 => (e16307 x y (y*x) z (Eq.trans (congrArg (fun j : X => (K j x)) (e2881 x y)) h1))
theorem e16309 [Identities X] [FlexibleAll X] (x y z : X) : (K x y) = z → (K (x*y) y) = z :=
  fun h1 => (e16308 y x z (Eq.trans (e12585 y x) h1))
theorem e16310 [Identities X] [FlexibleAll X] (x y z : X) : (K ((K x y)*z) z) = (K y (K x z)) :=
  (e16309 (K x y) z (K y (K x z)) (e3683 x y z))
theorem e16311 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(T y z)) (x*y)) = (K z (K y (x*y))) :=
  (Eq.symm (e12526 (K z (K y (x*y))) (K ((K y z)*(x*y)) (x*y)) (K (x*(T y z)) (x*y)) (Eq.symm (e16310 y z (x*y))) (e13855 y z x (x*y))))
theorem e16312 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(T y z)) (x*y)) = (K y (K z x)) :=
  (Eq.symm (e12439 (K y (K z x)) (K z (K y (x*y))) (K (x*(T y z)) (x*y)) (Eq.symm (e14123 z y x)) (e16311 x y z)))
theorem e16313 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(T (b x y) z)) y) = (K (b x y) (K z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*(T (b x y) z)) j)) (e3 x y))) (e16312 x (b x y) z))
theorem e16314 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(T (b x y) z)) y) = (K x (K (b x y) z)) :=
  (Eq.symm (e12439 (K x (K (b x y) z)) (K (b x y) (K z x)) (K (x*(T (b x y) z)) y) (Eq.symm (e2590 (b x y) z x)) (e16313 x y z)))
theorem e16315 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*(T (b x y) z)) y) = (K y (K x z)) :=
  (Eq.symm (e12439 (K y (K x z)) (K x (K (b x y) z)) (K (x*(T (b x y) z)) y) (Eq.symm (e13745 x y z)) (e16314 x y z)))
theorem e16316 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((x*y)*(T (R (T z (x*y)) x y) u)) ((z*x)*y)) = (K ((z*x)*y) (K (x*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((x*y)*(T j u)) ((z*x)*y))) (e2020 x y z))) (e16315 (x*y) ((z*x)*y) u))
theorem e16317 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((x*y)*(R (T (T z (x*y)) u) x y)) ((z*x)*y)) = (K ((z*x)*y) (K (x*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((x*y)*j) ((z*x)*y))) (Eq.symm (e55 (T z (x*y)) u x y)))) (e16316 x y z u))
theorem e16318 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((R (T x y) z u)*(z*u)) ((x*z)*u)) = (K ((x*z)*u) (K (z*u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j ((x*z)*u))) (e5582 (z*u) x y z u))) (e16317 z u x y))
theorem e16319 [Identities X] [FlexibleAll X] (x y z u : X) : (K (((T x y)*z)*u) ((x*z)*u)) = (K ((x*z)*u) (K (z*u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j ((x*z)*u))) (e72 (T x y) z u))) (e16318 x y z u))
theorem e16320 [Identities X] [FlexibleAll X] (x y z : X) : (K ((T x y)*z) (z*(T x z))) = (K (T x z) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (z*(T x z)))) (e99 z x y))) (e16312 z (T x z) y))
theorem e16321 [Identities X] [FlexibleAll X] (x y z : X) : (K ((T x y)*z) (x*z)) = (K (T x z) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((T x y)*z) j)) (e23 z x))) (e16320 x y z))
theorem e16322 [Identities X] [FlexibleAll X] (x y z : X) : (K ((T x y)*z) (x*z)) = (K z (K (T x z) y)) :=
  (Eq.symm (e12439 (K z (K (T x z) y)) (K (T x z) (K y z)) (K ((T x y)*z) (x*z)) (Eq.symm (e2590 (T x z) y z)) (e16321 x y z)))
theorem e16323 [Identities X] [FlexibleAll X] (x y z : X) : (K ((T x y)*z) (x*z)) = (K z (K x (T y z))) :=
  (Eq.trans (e16322 x y z) (congrArg (fun j : X => (K z j)) (e2562 x z y)))
theorem e16324 [Identities X] [FlexibleAll X] (x y z : X) : (K ((T x y)*z) (x*z)) = (K x (K z y)) :=
  (Eq.symm (e12439 (K x (K z y)) (K z (K x (T y z))) (K ((T x y)*z) (x*z)) (Eq.symm (e13760 z x y z)) (e16323 x y z)))
theorem e16325 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((T (R x y z) u)*(y*z)) ((x*y)*z)) = (K (R x y z) (K (y*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((T (R x y z) u)*(y*z)) j)) (e72 x y z))) (e16324 (R x y z) u (y*z)))
theorem e16326 [Identities X] [FlexibleAll X] (x y z u : X) : (K (((T x y)*z)*u) ((x*z)*u)) = (K (R x z u) (K (z*u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j ((x*z)*u))) (e359 x z u y))) (e16325 x z u y))
theorem e16327 [Identities X] [FlexibleAll X] (x y z u : X) : (K (((T x y)*z)*u) ((x*z)*u)) = (K (z*u) (K (R x z u) y)) :=
  (Eq.symm (e12439 (K (z*u) (K (R x z u) y)) (K (R x z u) (K (z*u) y)) (K (((T x y)*z)*u) ((x*z)*u)) (e2620 (z*u) (R x z u) y) (e16326 x y z u)))
theorem e16328 [Identities X] [FlexibleAll X] (x y z u : X) : (K (((T x y)*z)*u) ((x*z)*u)) = (K (z*u) (K (L x z u) y)) :=
  (Eq.trans (e16327 x y z u) (congrArg (fun j : X => (K (z*u) j)) (e12225 x z u y)))
theorem e16329 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (K (L y z u) w)) = (K x (K w y)) :=
  (e13335 x w (L y z u) (K x (K w y)) (e13578 x w y z u))
theorem e16330 [Identities X] [FlexibleAll X] (x y z u : X) : (K (((T x y)*z)*u) ((x*z)*u)) = (K (z*u) (K y x)) :=
  (e12526 (K (((T x y)*z)*u) ((x*z)*u)) (K (z*u) (K (L x z u) y)) (K (z*u) (K y x)) (e16328 x y z u) (e16329 (z*u) x z u y))
theorem e16331 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((x*y)*z) (K (y*z) u)) = (K (y*z) (K u x)) :=
  (e12526 (K ((x*y)*z) (K (y*z) u)) (K (((T x u)*y)*z) ((x*y)*z)) (K (y*z) (K u x)) (Eq.symm (e16319 x u y z)) (e16330 x u y z))
theorem e16332 [Identities X] (x y z u w : X) : (K x (K y (T z u))) = w → (K z (K x y)) = w :=
  fun h1 => (e13501 x z y w (Eq.trans (Eq.symm (e10821 x y z u)) h1))
theorem e16333 [Identities X] (x y z u : X) : (K ((x*y)*z) (K u (R (T x (y*z)) y z))) = (K ((x*y)*z) (K (y*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((x*y)*z) (K u j))) (e2020 y z x))) (e3348 ((x*y)*z) u (y*z)))
theorem e16334 [Identities X] (x y z u : X) : (K ((x*y)*z) (K u (L (T x (y*z)) y z))) = (K ((x*y)*z) (K (y*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((x*y)*z) j)) (e10250 u (T x (y*z)) y z))) (e16333 x y z u))
theorem e16335 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((x*y)*z) (K u (T x (y*z)))) = (K ((x*y)*z) (K (y*z) u)) :=
  (Eq.symm (e12526 (K ((x*y)*z) (K (y*z) u)) (K ((x*y)*z) (K u (L (T x (y*z)) y z))) (K ((x*y)*z) (K u (T x (y*z)))) (Eq.symm (e16334 x y z u)) (e13578 ((x*y)*z) u (T x (y*z)) y z)))
theorem e16336 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((x*y)*z) (K (y*z) u)) = (K x (K ((x*y)*z) u)) :=
  (Eq.symm (e16332 ((x*y)*z) u x (y*z) (K ((x*y)*z) (K (y*z) u)) (e16335 x y z u)))
theorem e16337 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K ((x*y)*z) u)) = (K (y*z) (K u x)) :=
  (Eq.symm (e12526 (K (y*z) (K u x)) (K ((x*y)*z) (K (y*z) u)) (K x (K ((x*y)*z) u)) (Eq.symm (e16331 x y z u)) (e16336 x y z u)))
theorem e16338 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K y (z*(u*x)))) = (K (u*z) (K y x)) :=
  (e16304 x x u z y (K (u*z) (K y x)) (e16337 x u z y))
theorem e16339 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K ((y*x)*z) u)) = (K (y*z) (K u x)) :=
  (e16300 x u z (y*x) (K (y*z) (K u x)) (e16338 x u z y))
theorem e16340 [Identities X] (x y z u w : X) : (K (b x (K y z)) (K u w)) = (K w (K u x)) :=
  (e13516 w u (b x (K y z)) (K w (K u x)) (e13525 w u x y z))
theorem e16341 [Identities X] (x y z u : X) : (K (s x y) (T z y)) = u → (K (b y x) z) = u :=
  fun h1 => (e13594 y (b y x) z u (Eq.trans (congrArg (fun j : X => (K (s j y) (T z y))) (e3 y x)) h1))
theorem e16342 [Identities X] (x y z u w : X) : (K (s x y) (K z u)) = w → (K (b y x) (K z u)) = w :=
  fun h1 => (e16341 x y (K z u) w (Eq.trans (e13337 (s x y) z u y) h1))
theorem e16343 [Identities X] (x y z u w v5 : X) : (K ((K x y)*z) (K u w)) = v5 → (K u (K w z)) = v5 :=
  fun h1 => (e13559 z u w v5 (Eq.trans (Eq.symm (e13475 x y z u w)) h1))
theorem e16344 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b (b x (K x y)) z) u) = (K ((s (y*x) y)*z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j z) u)) (e2604 y x))) (e14848 (s (y*x) y) z u))
theorem e16345 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (K ((s (y*z) y)*(b x u)) w)) = v5 → (K (b (b z (K z y)) u) (K x w)) = v5 :=
  fun h1 => (e16288 x (b z (K z y)) u w v5 (Eq.trans (congrArg (fun j : X => (K x j)) (e16344 z y (b x u) w)) h1))
theorem e16346 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b (b x (K x y)) z) (K u w)) = (K u (K ((b y (y*x))*(b u z)) w)) :=
  (e16345 u y x z w (K u (K ((b y (y*x))*(b u z)) w)) (e13536 u (y*x) y (b u z) w))
theorem e16347 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b (b x (K x y)) z) (K u w)) = (K u (K (x*(b u z)) w)) :=
  (Eq.trans (e16346 x y z u w) (congrArg (fun j : X => (K u (K (j*(b u z)) w))) (e9 y x)))
theorem e16348 [Identities X] (x y z u w : X) : (K (b (b x y) z) (K u w)) = (K (b y (x*z)) (K u w)) :=
  (Eq.symm (e12526 (K (b y (x*z)) (K u w)) (L (K (b (b x y) z) (K u w)) z x) (K (b (b x y) z) (K u w)) (Eq.symm (e3136 x y z (K u w))) (e12419 (b (b x y) z) u w z x)))
theorem e16349 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b (K x y) (x*z)) (K u w)) = (K u (K (x*(b u z)) w)) :=
  (Eq.symm (e12526 (K u (K (x*(b u z)) w)) (K (b (b x (K x y)) z) (K u w)) (K (b (K x y) (x*z)) (K u w)) (Eq.symm (e16347 x y z u w)) (e16348 x (K x y) z u w)))
theorem e16350 [Identities X] [FlexibleAll X] (x y z u w : X) : (K ((K x y)*(y*z)) (K u w)) = (K u (K (y*(b u z)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (K u w))) (e2524 y x (y*z)))) (e16349 y x z u w))
theorem e16351 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K (y*(b x z)) u)) = (K x (K u (y*z))) :=
  (Eq.symm (e16343 (1:X) y (y*z) x u (K x (K (y*(b x z)) u)) (e16350 (1:X) y z x u)))
theorem e16352 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K y ((b x z)*u))) = (K x (K y (u*z))) :=
  (e16302 x u (b x z) y (K x (K y (u*z))) (e16351 x u z y))
theorem e16353 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (K y (z*(x*u)))) = (K x (K y (u*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (j*z)))) (e9 x u))) (e16352 x y (x*u) z)))
theorem e16354 [Identities X] [FlexibleAll X] (x y z u : X) : (K (s (K x y) x) (K z (u*(L y x (b x (1:X)))))) = (K (s (K x y) x) (K z ((y*x)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (K x y) x) (K z (u*j)))) (e14485 x y))) (e16353 (s (K x y) x) z u (y*x)))

end AimBound.Cert
