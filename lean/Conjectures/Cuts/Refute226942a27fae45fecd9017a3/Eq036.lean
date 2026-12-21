import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq035

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:7091. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e19852 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z (s ((u*w)*(b w v5)) (u*v5)))) = ((K x y)*(a x z (a u w (K (b w v5) y)))) :=
  (Eq.symm (Eq.trans (e19848 x y z u w (b w v5)) (congrArg (fun j : X => (K x (L y z j))) (Eq.symm (e19847 u w v5)))))
theorem e19853 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z (s ((u*w)*(b w v5)) (u*v5)))) = ((K x y)*(a x z (a u y (K w v5)))) :=
  (Eq.trans (e19852 x y z u w v5) (congrArg (fun j : X => ((K x y)*(a x z j))) (e19851 u w v5 y)))
theorem e19854 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z (s ((u*w)*(b w v5)) (u*v5)))) = (K x (L y z (a w v5 u))) :=
  (Eq.symm (e12439 (K x (L y z (a w v5 u))) ((K x y)*(a x z (a u y (K w v5)))) (K x (L y z (s ((u*w)*(b w v5)) (u*v5)))) (Eq.symm (e19849 x y z u w v5)) (e19853 x y z u w v5)))
theorem e19855 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y z (a u w (b w v5)))) = (K x (L y z (a w v5 u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y z j))) (e19847 u w v5))) (e19854 x y z u w v5))
theorem e19856 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (b (y*(z*(u*(b (z*u) (1:X))))) w) (a z u (b (z*u) (1:X))) y)) = (K x ((a z u (b (z*u) (1:X)))*(b y w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (b (y*j) w) (a z u (b (z*u) (1:X))) y))) (e18323 z u (1:X)))) (e19815 x y (a z u (b (z*u) (1:X))) w))
theorem e19857 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (b (y*(a z (b z (1:X)) u)) w) (a u z (b (u*z) (1:X))) y)) = (K x ((a u z (b (u*z) (1:X)))*(b y w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (b (y*j) w) (a u z (b (u*z) (1:X))) y))) (e17417 u z))) (e19856 x y u z w))
theorem e19858 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (b (y*(a z (b z (1:X)) u)) w) (a u z (b z (1:X))) y)) = (K x ((a u z (b (u*z) (1:X)))*(b y w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (b (y*(a z (b z (1:X)) u)) w) j y))) (e19303 u z))) (e19857 x y z u w))
theorem e19859 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : ((K x y)*(a x z (a u w (K v5 y)))) = v6 → (K x (L y z (a u w v5))) = v6 :=
  fun h1 => (e15893 x y z (a u w v5) v6 (Eq.trans (congrArg (fun j : X => ((K x y)*(a x z j))) (Eq.symm (e12590 u w v5 y))) h1))
theorem e19860 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x (a y z (K u w)) v5) = (a x (a y z u) (K v5 w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j v5)) (Eq.symm (e12590 y z u w)))) (e16744 x (a y z u) w v5))
theorem e19861 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x (a y z (K u w)) v5) = (a x y (K v5 (a w z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j v5)) (Eq.symm (e13311 y z u w)))) (e16744 x y (a w z u) v5))
theorem e19862 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x (a y z u) (K w v5)) = (a x y (K w (a v5 z u))) :=
  (e12526 (a x (a y z u) (K w v5)) (a x (a y z (K u v5)) w) (a x y (K w (a v5 z u))) (Eq.symm (e19860 x y z u v5 w)) (e19861 x y z u v5 w))
theorem e19863 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x (a y z u) (K w v5)) = (a x y (a w z (K u v5))) :=
  (Eq.trans (e19862 x y z u w v5) (congrArg (fun j : X => (a x y j)) (Eq.symm (e13311 w z u v5))))
theorem e19864 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((K x y)*(a x z (a u w (K v5 y)))) = (K x (L y (a z w v5) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e19863 x z w v5 u y))) (e14489 x y (a z w v5) u))
theorem e19865 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y (a z u w) v5)) = (K x (L y z (a v5 u w))) :=
  (Eq.symm (e19859 x y z v5 u w (K x (L y (a z u w) v5)) (e19864 x y z v5 u w)))
theorem e19866 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (b (y*(a z (b z (1:X)) u)) w) u (a y z (b z (1:X))))) = (K x ((a u z (b (u*z) (1:X)))*(b y w))) :=
  (Eq.symm (e12526 (K x ((a u z (b (u*z) (1:X)))*(b y w))) (K x (L (b (y*(a z (b z (1:X)) u)) w) (a u z (b z (1:X))) y)) (K x (L (b (y*(a z (b z (1:X)) u)) w) u (a y z (b z (1:X))))) (Eq.symm (e19858 x y z u w)) (e19865 x (b (y*(a z (b z (1:X)) u)) w) u z (b z (1:X)) y)))
theorem e19867 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (b (y*(a z (b z (1:X)) u)) w) u (a z (1:X) y))) = (K x ((a u z (b (u*z) (1:X)))*(b y w))) :=
  (e12526 (K x (L (b (y*(a z (b z (1:X)) u)) w) u (a z (1:X) y))) (K x (L (b (y*(a z (b z (1:X)) u)) w) u (a y z (b z (1:X))))) (K x ((a u z (b (u*z) (1:X)))*(b y w))) (Eq.symm (e19855 x (b (y*(a z (b z (1:X)) u)) w) u y z (1:X))) (e19866 x y z u w))
theorem e19868 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (b (y*(a z (b z (1:X)) u)) w) u (1:X))) = (K x ((a u z (b (u*z) (1:X)))*(b y w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L (b (y*(a z (b z (1:X)) u)) w) u j))) (e7443 z y))) (e19867 x y z u w))
theorem e19869 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((a y z (b (y*z) (1:X)))*(b u w))) = (K x (b (u*(a z (b z (1:X)) y)) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12848 (b (u*(a z (b z (1:X)) y)) w) y))) (e19868 x u z y w)))
theorem e19870 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (y*(a z (b z (1:X)) u)) w)) = (K x ((a z z u)*(b y w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*(b y w)))) (e19846 u z))) (e19869 x u z y w)))
theorem e19871 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (y*(a z z (b u (1:X)))) w)) = (K x ((a z z u)*(b y w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*j) w))) (e17154 z u))) (e19870 x y z u w))
theorem e19872 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y (b (a z z (b u (1:X))) w))) = (K x ((a z z u)*(b y w))) :=
  (e19845 x y z (b u (1:X)) w (K x ((a z z u)*(b y w))) (e19871 x y z u w))
theorem e19873 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y (b (a z u u) w))) = (K x ((a u u z)*(b y w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (b j w)))) (e17488 u z))) (e19872 x y u z w))
theorem e19874 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y ((a z z u)*w))) = (K x ((a z z u)*(b y w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e18161 u z w))) (e19873 x y u z w))
theorem e19875 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y (z*(a u u w)))) = (K x ((a u u w)*(b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e18732 u w z))) (e19874 x y u w z))
theorem e19876 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (a y z z) u)) = w → (K x ((a z z y)*u)) = w :=
  fun h1 => (e13384 x (a z z y) u w (Eq.trans (congrArg (fun j : X => (K x (b j u))) (e17489 z y)) h1))
theorem e19877 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (y*x) z)) = u → (K x (b y z)) = u :=
  fun h1 => (e14038 x (b y z) u (Eq.trans (Eq.symm (e14658 x y z)) h1))
theorem e19878 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (x*y) z)) = u → (K x (b y z)) = u :=
  fun h1 => (e19877 x y z u (Eq.trans (e3001 x y z) h1))
theorem e19879 [FlexibleAll X] (x y z : X) : ((x*y)*x) = (x*z) → (y*x) = z :=
  fun h1 => (e24 x (y*x) z (Eq.trans (Eq.symm (e12435 x y)) h1))
theorem e19880 [FlexibleAll X] (x y z : X) : (x*y) = (z*x) → ((b x z)*x) = y :=
  fun h1 => (e19879 x (b x z) y (Eq.trans (congrArg (fun j : X => (j*x)) (e3 x z)) (Eq.symm h1)))
theorem e19881 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (x*(a y z z)) u)*(x*(a y z z))) = (T u x) :=
  (e19880 (x*(a y z z)) (T u x) u (e18606 x y z u))
theorem e19882 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b (x*(a y z z)) u)*(x*(a y z z))) u) = (K x (b (x*(a y z z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e18606 x y z (b (x*(a y z z)) u)))) (e2725 (x*(a y z z)) u x))
theorem e19883 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (x*(a y z z)) u)) = (b (T u x) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e19881 x y z u))) (e19882 x y z u)))
theorem e19884 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (x*(a y z z)) u)) = (K x u) :=
  (Eq.symm (e12439 (K x u) (b (T u x) u) (K x (b (x*(a y z z)) u)) (e2347 x u) (e19883 x y z u)))
theorem e19885 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (a y z z) u)) = (K x u) :=
  (e19878 x (a y z z) u (K x u) (e19884 x y z u))
theorem e19886 [Identities X] [FlexibleAll X] (x y z u : X) : (K x ((a y y z)*u)) = (K x u) :=
  (e19876 x z y u (K x u) (e19885 x z y u))
theorem e19887 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y (z*(a u u w)))) = (K x (b y z)) :=
  (e12526 (K x (b y (z*(a u u w)))) (K x ((a u u w)*(b y z))) (K x (b y z)) (e19875 x y z u w) (e19886 x u w (b y z)))
theorem e19888 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (L z u (b u z)))) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (Eq.symm (e19196 z u)))) (e19887 x y z u z))
theorem e19889 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y (L z u (b u (1:X))))) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (Eq.symm (e19834 z u)))) (e19888 x y z u))
theorem e19890 [Identities X] [FlexibleAll X] (x y z : X) : (x*((b x (1:X))*y)) = z → (L y x (b x (1:X))) = z :=
  fun h1 => (e12609 x (L y x (b x (1:X))) z (Eq.trans (congrArg (fun j : X => (x*j)) (e12703 x y)) h1))
theorem e19891 [Identities X] [FlexibleAll X] (x y : X) : (R (b x (1:X)) (b y (1:X)) y) = ((b (y*x) (1:X))*y) :=
  (Eq.symm (e16899 ((b (y*x) (1:X))*y) (1:X) (L x y (b y (1:X))) (R (b x (1:X)) (b y (1:X)) y) (e17636 y x) (e13122 x y y)))
theorem e19892 [Identities X] [FlexibleAll X] (x y : X) : ((b (x*(b y (1:X))) (1:X))*x) = (R y (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b x (1:X)) x)) (e12437 y))) (e19891 (b y (1:X)) x)))
theorem e19893 [Identities X] [FlexibleAll X] (x y : X) : (x*(b ((b y (1:X))*x) (1:X))) = (R y (b x (1:X)) x) :=
  (e12526 (x*(b ((b y (1:X))*x) (1:X))) ((b (x*(b y (1:X))) (1:X))*x) (R y (b x (1:X)) x) (Eq.symm (e17637 x (b y (1:X)))) (e19892 x y))
theorem e19894 [Identities X] [FlexibleAll X] (x y : X) : (x*((b x (1:X))*y)) = (R y (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e13108 y x))) (e19893 x y))
theorem e19895 [Identities X] [FlexibleAll X] (x y : X) : (R x (b y (1:X)) y) = (L x y (b y (1:X))) :=
  (Eq.symm (e19890 y x (R x (b y (1:X)) y) (e19894 y x)))
theorem e19896 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y (b z (1:X))) (1:X)) = u → (R (b x (1:X)) (b y (1:X)) z) = u :=
  fun h1 => (e17109 (R (b x (1:X)) (b y (1:X)) z) u (Eq.trans (congrArg (fun j : X => (b j (1:X))) (e13122 x y z)) h1))
theorem e19897 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (x*y) (1:X))*(b (b x (1:X)) (L (L y x (b x (1:X))) z u))) = (b (L y x (b x (1:X))) (L (L y x (b x (1:X))) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j (1:X))*(b (b x (1:X)) (L (L y x (b x (1:X))) z u)))) (e12778 x y))) (e19009 (b x (1:X)) (L y x (b x (1:X))) z u))
theorem e19898 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y (b y (1:X))) (L (L x y (b y (1:X))) z u)) = ((b (y*x) (1:X))*(y*(L x z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (y*x) (1:X))*j)) (e19026 y x z u))) (e19897 y x z u)))
theorem e19899 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b (L x y z) x) u (b u (1:X))) (1:X)) = ((b (u*x) (1:X))*(u*(L x y z))) :=
  (e17402 x u (b u (1:X)) y z ((b (u*x) (1:X))*(u*(L x y z))) (e19898 x u y z))
theorem e19900 [Identities X] [FlexibleAll X] (x y z u : X) : (R (b (b (L x y z) x) (1:X)) (b u (1:X)) u) = ((b (u*x) (1:X))*(u*(L x y z))) :=
  (e19896 (b (L x y z) x) u u ((b (u*x) (1:X))*(u*(L x y z))) (e19899 x y z u))
theorem e19901 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (x*y) (1:X))*(x*(L y z u))) = (R (b y (L y z u)) (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b x (1:X)) x)) (e17008 y z u))) (e19900 y z u x)))
theorem e19902 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (x*y) (1:X))*(x*(L y z u))) = (L (b y (L y z u)) x (b x (1:X))) :=
  (Eq.symm (e12439 (L (b y (L y z u)) x (b x (1:X))) (R (b y (L y z u)) (b x (1:X)) x) ((b (x*y) (1:X))*(x*(L y z u))) (Eq.symm (e19895 (b y (L y z u)) x)) (e19901 x y z u)))
theorem e19903 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b y ((b z (1:X))*u))) = (K x (b y (b z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e18863 z u))) (e19887 x y (b z u) z u))
theorem e19904 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y ((b (z*u) (1:X))*(z*(L u w v5))))) = (K x (b y (b z ((s z u)*(L u w v5))))) :=
  (Eq.trans (e19903 x y (z*u) (z*(L u w v5))) (congrArg (fun j : X => (K x (b y j))) (e16961 z u w v5)))
theorem e19905 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y (L (b z (L z u w)) v5 (b v5 (1:X))))) = (K x (b y (b v5 ((s v5 z)*(L z u w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e19902 v5 z u w))) (e19904 x y v5 z u w))
theorem e19906 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (b y (b z ((s z u)*(L u w v5))))) = (K x (b y (b u (L u w v5)))) :=
  (Eq.symm (e12526 (K x (b y (b u (L u w v5)))) (K x (b y (L (b u (L u w v5)) z (b z (1:X))))) (K x (b y (b z ((s z u)*(L u w v5))))) (Eq.symm (e19889 x y (b u (L u w v5)) z)) (e19905 x y u w v5 z)))
theorem e19907 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b y (b (z*u) (s (z*(u*w)) w)))) = (K x (b y (b w (L w u z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y (b (z*u) j)))) (e5354 z u w))) (e19906 x y (z*u) w u z))
theorem e19908 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b x (1:X)) (b y (b z (L z u w)))) = (K x ((a w u z)*y)) :=
  (Eq.symm (e12526 (K x ((a w u z)*y)) (K (b x (1:X)) (b y (b (w*u) (s (w*(u*z)) z)))) (K (b x (1:X)) (b y (b z (L z u w)))) (Eq.symm (e19833 x y w u z)) (e19907 (b x (1:X)) y w u z)))
theorem e19909 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (b (b y (L y z u)) w)) = (K x ((a u z y)*w)) :=
  (e17132 x w (b y (L y z u)) (K x ((a u z y)*w)) (e19908 x w y z u))
theorem e19910 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((b (L y z u) y)*w)) = (K x ((a u z y)*w)) :=
  (e12526 (K x ((b (L y z u) y)*w)) (K x (b (b y (L y z u)) w)) (K x ((a u z y)*w)) (Eq.symm (e15069 x y (L y z u) w)) (e19909 x y z u w))
theorem e19911 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (y*(b (L y z u) w))) = (K x ((a u z y)*w)) :=
  (e12526 (K x (y*(b (L y z u) w))) (K x ((b (L y z u) y)*w)) (K x ((a u z y)*w)) (Eq.symm (e19821 x y z u w)) (e19910 x y z u w))
theorem e19912 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((a y z u)*(L (b u (L u z y)) u w))) = (a w u (K (L (b u (L u z y)) u w) x)) :=
  (Eq.symm (e12526 (a w u (K (L (b u (L u z y)) u w) x)) (K x (u*(b (L u z y) (L (b u (L u z y)) u w)))) (K x ((a y z u)*(L (b u (L u z y)) u w))) (Eq.symm (e19800 x u z y w)) (e19911 x u z y (L (b u (L u z y)) u w))))
theorem e19913 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((a y z u)*(L (b u (L u z y)) u w))) = (a w u (a x z (K u (L y u w)))) :=
  (Eq.trans (e19912 x y z u w) (congrArg (fun j : X => (a w u j)) (e18957 u z y u w x)))
theorem e19914 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x ((a y z u)*(L (b u (L u z y)) u w))) = (1:X) :=
  (Eq.symm (e12439 (1:X) (a w u (a x z (K u (L y u w)))) (K x ((a y z u)*(L (b u (L u z y)) u w))) (Eq.symm (e8965 w u x z (L y u w))) (e19913 x y z u w)))
theorem e19915 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (x*(T (a y x (L (b x (L x z u)) x y)) w)) = v5 → ((b (L (b x (L x z u)) x y) (L x z u))*(K w (b (b (L (b x (L x z u)) x y) (L x z u)) x))) = v5 :=
  fun h1 => (e16752 x (b (L (b x (L x z u)) x y) (L x z u)) w v5 (Eq.trans (congrArg (fun j : X => (x*(T j w))) (Eq.symm (e19794 y x z u))) h1))
theorem e19916 [Identities X] (x y z u w v5 : X) : (L (L (b (L x y z) u) w v5) (L x y z) (z*y)) = (L (b (z*(y*x)) ((z*y)*u)) w v5) :=
  (Eq.trans (e17327 (L x y z) u w v5 (z*y)) (congrArg (fun j : X => (L (b j ((z*y)*u)) w v5)) (e37 z y x)))
theorem e19917 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (L (b (L x y z) x) u w) (L x u w) (z*y)) = (a (b (L x u w) (1:X)) (b y (1:X)) (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (L x u w) (z*y))) (e13130 x u w y z))) (e17406 (L x u w) y z))
theorem e19918 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (x*(y*z)) ((x*y)*z)) y x) = (a (b (L z y x) (1:X)) (b y (1:X)) (b x (1:X))) :=
  (e12526 (L (b (x*(y*z)) ((x*y)*z)) y x) (L (L (b (L z y x) z) y x) (L z y x) (x*y)) (a (b (L z y x) (1:X)) (b y (1:X)) (b x (1:X))) (Eq.symm (e19916 z y x z y x)) (e19917 z y x y x))
theorem e19919 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (L x y z) (1:X)) (b y (1:X)) (b z (1:X))) = (L (a z y x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (Eq.symm (e267 z y x)))) (e19918 z y x)))
theorem e19920 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (b (a x y (L z y x)) (x*y))) = (b (L (a x y z) y x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e19919 z y x))) (e17999 (L z y x) y x)))
theorem e19921 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (s (x*(y*(L z y x))) (L z y x))) = (b (y*z) (y*(L z y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(L z y x)))) (e2156 x y z))) (e17550 x y (L z y x))))
theorem e19922 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (s (x*(y*(L z y x))) (L z y x))) = (b y ((s y z)*(L z y x))) :=
  (Eq.symm (e12439 (b y ((s y z)*(L z y x))) (b (y*z) (y*(L z y x))) (b (x*y) (s (x*(y*(L z y x))) (L z y x))) (Eq.symm (e16961 y z y x)) (e19921 x y z)))
theorem e19923 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (b (a x y (L z y x)) (x*y))) = (b y ((s y z)*(L z y x))) :=
  (e12526 (b (x*y) (b (a x y (L z y x)) (x*y))) (b (x*y) (s (x*(y*(L z y x))) (L z y x))) (b y ((s y z)*(L z y x))) (e18978 (x*y) x y (L z y x)) (e19922 x y z))
theorem e19924 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (a x y z) y x) (1:X)) = (b y ((s y z)*(L z y x))) :=
  (e12526 (b (L (a x y z) y x) (1:X)) (b (x*y) (b (a x y (L z y x)) (x*y))) (b y ((s y z)*(L z y x))) (Eq.symm (e19920 x y z)) (e19923 x y z))
theorem e19925 [Identities X] [FlexibleAll X] (x y z : X) : (b x ((s x y)*(L y x z))) = (b (a z x y) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e13154 z x y x))) (e19924 z x y)))
theorem e19926 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b x ((s x (L y z u))*y)) x) = (b x (y*(b (L y z u) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e18040 y z u x))) (e43 (y*(b (L y z u) x)) x))
theorem e19927 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (b x ((s x (L y z u))*y)) x) = (b x w) → (y*(b (L y z u) x)) = w :=
  fun h1 => (e12576 x (y*(b (L y z u) x)) w (Eq.trans (Eq.symm (e19926 x y z u)) h1))
theorem e19928 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((K y x)*(s y (L x z u)))) = ((s y (L x z u))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e12541 y x (L x z u))))) (e17914 x y z u))
theorem e19929 [Identities X] [FlexibleAll X] (x y z : X) : ((T x (b y x))*z) = (x*((K y x)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(j*z))) (e12562 x y))) (e2560 x (b y x) z)))
theorem e19930 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (T x (b y x)) z u) y) = (s y (L x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s y (L j z u))) (e12476 x y))) (e13188 y (T x (b y x)) z u)))
theorem e19931 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((T y (b x y))*(b (L (T y (b x y)) z u) x))) = (b (x*(L y z u)) ((T y (b x y))*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((T y (b x y))*x))) (e18195 y x z u))) (e13200 (T y (b x y)) z u x)))
theorem e19932 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((T y (b x y))*(b (L (T y (b x y)) z u) x))) = (b (x*(L y z u)) (y*((K x y)*x))) :=
  (Eq.trans (e19931 x y z u) (congrArg (fun j : X => (b (x*(L y z u)) j)) (e19929 y x x)))
theorem e19933 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((T y (b x y))*(b (L (T y (b x y)) z u) x))) = (b (x*(L y z u)) (x*y)) :=
  (Eq.trans (e19932 x y z u) (congrArg (fun j : X => (b (x*(L y z u)) j)) (e3935 y x)))
theorem e19934 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((T y (b x y))*(s x (L y z u)))) = (b (x*(L y z u)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((T y (b x y))*j))) (e19930 y x z u))) (e19933 x y z u))
theorem e19935 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (y*((K x y)*(s x (L y z u))))) = (b (x*(L y z u)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e19929 y x (s x (L y z u))))) (e19934 x y z u))
theorem e19936 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(L y z u)) (x*y)) = (b x ((s x (L y z u))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e19928 y x z u))) (e19935 x y z u)))
theorem e19937 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x y) ((s (s x y) (L y z u))*y)) = (b ((s x y)*(L y z u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s x y)*(L y z u)) j)) (e17 x y))) (e19936 (s x y) y z u)))
theorem e19938 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((s x y)*(L y z u)) x) = (b (s x y) (s x (L y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) j)) (e13715 x y z u))) (e19937 x y z u)))
theorem e19939 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s x y) (s x (L y z u))) = (b x ((s x (L y z u))*y)) :=
  (e12526 (b (s x y) (s x (L y z u))) (b ((s x y)*(L y z u)) x) (b x ((s x (L y z u))*y)) (Eq.symm (e19938 x y z u)) (e18790 x y z u))
theorem e19940 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (b x (s x (L y z u))) w) = (b x (s x (L (T y w) z u))) :=
  (Eq.trans (e13053 x (L y z u) w) (congrArg (fun j : X => (b x (s x j))) (Eq.symm (e41 y w z u))))
theorem e19941 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (L x y z)) x (b x u)) = (L (b x (L x y z)) x u) :=
  (e12439 (L (b x (L x y z)) x (b x u)) (b u ((s u x)*(L x y z))) (L (b x (L x y z)) x u) (e12553 x (L x y z) u) (e16962 x y z u))
theorem e19942 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (T (b x (L x y z)) u) x (b x w)) = (T (L (b x (L x y z)) x w) u) :=
  (Eq.trans (e41 (b x (L x y z)) u x (b x w)) (congrArg (fun j : X => (T j u)) (e19941 x y z w)))
theorem e19943 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (T (b x (L x y z)) u) x (b x w)) = (L (T (b x (L x y z)) u) x w) :=
  (Eq.symm (e12439 (L (T (b x (L x y z)) u) x w) (T (L (b x (L x y z)) x w) u) (L (T (b x (L x y z)) u) x (b x w)) (e41 (b x (L x y z)) u x w) (e19942 x y z u w)))
theorem e19944 [Identities X] [FlexibleAll X] (x y z : X) : (b x (s x (L y z (b z x)))) = (b ((s x z)*(z*y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e14662 x y z))) (e12760 x (L y z (b z x)))))
theorem e19945 [Identities X] [FlexibleAll X] (x y z u w : X) : (b ((s x y)*(y*(T (b y (L y z u)) w))) x) = (b x (s x (L (T (b y (L y z u)) w) y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (s x j))) (e19943 y z u w x))) (e19944 x (T (b y (L y z u)) w) y)))
theorem e19946 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (b x (s x (L (b y (L y z u)) y x))) w) = (b ((s x y)*(y*(T (b y (L y z u)) w))) x) :=
  (e12439 (T (b x (s x (L (b y (L y z u)) y x))) w) (b x (s x (L (T (b y (L y z u)) w) y x))) (b ((s x y)*(y*(T (b y (L y z u)) w))) x) (e19940 x (b y (L y z u)) y x w) (e19945 x y z u w))
theorem e19947 [Identities X] [FlexibleAll X] (x y z u w : X) : (b ((s x y)*(y*(T (b y (L y z u)) w))) x) = (T (b ((s x y)*(L y z u)) x) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j w)) (e18789 x y z u))) (e19946 x y z u w)))
theorem e19948 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (b ((s x y)*(L y z u)) x) w) = (b ((s x y)*(L y z (T u w))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s x y)*j) x)) (e18144 y z u w))) (e19947 x y z u w)))
theorem e19949 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (b ((s x y)*(L y z u)) x) w) = (b (s x y) (s x (L y z (T u w)))) :=
  (Eq.symm (e12439 (b (s x y) (s x (L y z (T u w)))) (b ((s x y)*(L y z (T u w))) x) (T (b ((s x y)*(L y z u)) x) w) (Eq.symm (e19938 x y z (T u w))) (e19948 x y z u w)))
theorem e19950 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (b (s x y) (s x (L y z u))) w) = (b (s x y) (s x (L y z (T u w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j w)) (e19938 x y z u))) (e19949 x y z u w))
theorem e19951 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (b (s x y) (s x (L y z u))) w) = (b x ((s x (L y z (T u w)))*y)) :=
  (e12526 (T (b (s x y) (s x (L y z u))) w) (b (s x y) (s x (L y z (T u w)))) (b x ((s x (L y z (T u w)))*y)) (e19950 x y z u w) (e19939 x y z (T u w)))
theorem e19952 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (b x ((s x (L y z u))*y)) w) = (b x ((s x (L y z (T u w)))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j w)) (e19939 x y z u))) (e19951 x y z u w))
theorem e19953 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x (L y z (T u x)))*y) = (y*(b (L y z u) x)) :=
  (Eq.symm (e19927 x y z u ((s x (L y z (T u x)))*y) (e19952 x y z u x)))
theorem e19954 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b x ((s x y)*(L y z u)))*(x*y)) = w → (T (x*(L y z u)) (x*y)) = w :=
  fun h1 => (e13613 (x*y) (x*(L y z u)) w (Eq.trans (congrArg (fun j : X => (j*(x*y))) (e16961 x y z u)) h1))
theorem e19955 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (b x (1:X)) y)*(L (T (b (b x (1:X)) (1:X)) (x*y)) z u)) = (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) z u)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (T (b (b x (1:X)) (1:X)) (x*y)) z u))) (e17253 x y))) (e17836 (b x (1:X)) (x*y) z u))
theorem e19956 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (x*u)) = ((T (b x (1:X)) u)*(L (T x (x*u)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x (1:X)) u)*(L (T j (x*u)) y z))) (e12437 x))) (e19955 x u y z)))
theorem e19957 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (x*u)) = ((T (b x (1:X)) u)*(L (T x u) y z)) :=
  (Eq.trans (e19956 x y z u) (congrArg (fun j : X => ((T (b x (1:X)) u)*(L j y z))) (e12458 x u)))
theorem e19958 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (b x (1:X)) y)*(L (T x y) z u)) = (b (T x y) (L (T x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (T x y) z u))) (Eq.symm (e13229 x y)))) (e16974 (T x y) z u))
theorem e19959 [Identities X] [FlexibleAll X] (x y z : X) : (b (T x y) (1:X)) = z → (T (b x (1:X)) y) = z :=
  fun h1 => (e17109 (T (b x (1:X)) y) z (Eq.trans (congrArg (fun j : X => (b j (1:X))) (e14150 x y)) h1))
theorem e19960 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T (b (L x y z) x) u) (1:X)) = (b (T x u) (L (T x u) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e19562 x u y z))) (e17008 (T x u) y z))
theorem e19961 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b (b (L x y z) x) (1:X)) u) = (b (T x u) (L (T x u) y z)) :=
  (e19959 (b (L x y z) x) u (b (T x u) (L (T x u) y z)) (e19960 x y z u))
theorem e19962 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T x y) (L (T x y) z u)) = (T (b x (L x z u)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e17008 x z u))) (e19961 x z u y)))
theorem e19963 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (b x (1:X)) y)*(L (T x y) z u)) = (T (b x (L x z u)) y) :=
  (e12526 ((T (b x (1:X)) y)*(L (T x y) z u)) (b (T x y) (L (T x y) z u)) (T (b x (L x z u)) y) (e19958 x y z u) (e19962 x y z u))
theorem e19964 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (x*u)) = (T (b x (L x y z)) u) :=
  (e12526 (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (x*u)) ((T (b x (1:X)) u)*(L (T x u) y z)) (T (b x (L x y z)) u) (e19957 x y z u) (e19963 x u y z))
theorem e19965 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b x (L x y z)) (u*x)) = (T (b x (L x y z)) u) :=
  (e12526 (T (b x (L x y z)) (u*x)) (T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (x*u)) (T (b x (L x y z)) u) (Eq.symm (e7873 x y z u)) (e19964 x y z u))
theorem e19966 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x ((s x y)*(L y z u)))*(x*y)) = (x*(y*(T (b y (L y z u)) (x*y)))) :=
  (Eq.symm (Eq.trans (e3085 x y (b y (L y z u))) (congrArg (fun j : X => (j*(x*y))) (e16962 y z u x))))
theorem e19967 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x ((s x y)*(L y z u)))*(x*y)) = (x*(y*(T (b y (L y z u)) x))) :=
  (Eq.trans (e19966 x y z u) (congrArg (fun j : X => (x*(y*j))) (e19965 y z u x)))
theorem e19968 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(y*(T (b y (L y z u)) x))) = (T (x*(L y z u)) (x*y)) :=
  (Eq.symm (e19954 x y z u (x*(y*(T (b y (L y z u)) x))) (e19967 x y z u)))
theorem e19969 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(L y z u)) (x*y)) = (x*(L y z (T u x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e18144 y z u x))) (e19968 x y z u)))
theorem e19970 [Identities X] [FlexibleAll X] (x y z u : X) : (s (T (x*(L y z u)) (x*y)) (x*y)) = (b x ((s x y)*(L y z u))) :=
  (e15660 (x*y) (x*(L y z u)) (b x ((s x y)*(L y z u))) (e16961 x y z u))
theorem e19971 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(L y z (T u x))) (x*y)) = (b x ((s x y)*(L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*y))) (e19969 x y z u))) (e19970 x y z u))
theorem e19972 [Identities X] [FlexibleAll X] (x y : X) : (L (T (b x (1:X)) (b y (1:X))) x y) = (s y (y*x)) :=
  (e12526 (L (T (b x (1:X)) (b y (1:X))) x y) (T (b (y*x) y) (b y (1:X))) (s y (y*x)) (Eq.symm (e250 y x (b y (1:X)))) (e12798 (y*x) y))
theorem e19973 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((T (b x (1:X)) (b y (1:X)))*(L (b (T (b x (1:X)) (b y (1:X))) (1:X)) z u)) x y) = ((s y (y*x))*(L (b (L (T (b x (1:X)) (b y (1:X))) x y) (1:X)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (L (T (b x (1:X)) (b y (1:X))) x y) (1:X)) z u))) (e19972 x y))) (e226 (T (b x (1:X)) (b y (1:X))) x y z u)))
theorem e19974 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((T (b x (1:X)) (b y (1:X)))*(L (b (T (b x (1:X)) (b y (1:X))) (1:X)) z u)) x y) = ((s y (y*x))*(L (b (s y (y*x)) (1:X)) z u)) :=
  (Eq.trans (e19973 x y z u) (congrArg (fun j : X => ((s y (y*x))*(L (b j (1:X)) z u))) (e19972 x y)))
theorem e19975 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((T (b x (1:X)) (b y (1:X)))*(L (b (T (b x (1:X)) (b y (1:X))) (1:X)) z u)) x y) = (s (y*(L (b y (y*x)) z u)) (y*x)) :=
  (Eq.symm (e12439 (s (y*(L (b y (y*x)) z u)) (y*x)) ((s y (y*x))*(L (b (s y (y*x)) (1:X)) z u)) (L ((T (b x (1:X)) (b y (1:X)))*(L (b (T (b x (1:X)) (b y (1:X))) (1:X)) z u)) x y) (Eq.symm (e1426 y (y*x) z u)) (e19974 x y z u)))
theorem e19976 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((T (b x (1:X)) (b y (1:X)))*(L (b (T (b x (1:X)) (b y (1:X))) (1:X)) z u)) x y) = (s (y*(L x z u)) (y*x)) :=
  (Eq.trans (e19975 x y z u) (congrArg (fun j : X => (s (y*(L j z u)) (y*x))) (e9 y x)))
theorem e19977 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((T (b x (1:X)) (b y (1:X)))*(L (T x (b y (1:X))) z u)) x y) = (s (y*(L x z u)) (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((T (b x (1:X)) (b y (1:X)))*(L j z u)) x y)) (e14150 x (b y (1:X))))) (e19976 x y z u))
theorem e19978 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T (b x (L x y z)) (b u (1:X))) x u) = (s (u*(L x y z)) (u*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x u)) (e19963 x (b u (1:X)) y z))) (e19977 x u y z))
theorem e19979 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(s (b y (L y z u)) x)) y x) = (s (x*(L y z u)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e13233 (b y (L y z u)) x))) (e19978 y z u x))
theorem e19980 [Identities X] (x y z u w : X) : (x*(s (L y z u) x)) = w → (L (x*(s y x)) z u) = w :=
  fun h1 => (e12609 x (L (x*(s y x)) z u) w (Eq.trans (congrArg (fun j : X => (x*j)) (e4153 x y z u)) h1))
theorem e19981 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(s (L (b y (L y z u)) y x) x)) = (s x ((s x (L y z u))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e17355 x y z u))) (e13231 x (L (b y (L y z u)) y x))))
theorem e19982 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(s (b y (L y z u)) x)) y x) = (s x ((s x (L y z u))*y)) :=
  (e19980 x (b y (L y z u)) y x (s x ((s x (L y z u))*y)) (e19981 x y z u))
theorem e19983 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(L y z u)) (x*y)) = (s x ((s x (L y z u))*y)) :=
  (e12526 (s (x*(L y z u)) (x*y)) (L (x*(s (b y (L y z u)) x)) y x) (s x ((s x (L y z u))*y)) (Eq.symm (e19979 x y z u)) (e19982 x y z u))
theorem e19984 [Identities X] [FlexibleAll X] (x y z u : X) : (s x ((s x (L y z (T u x)))*y)) = (b x ((s x y)*(L y z u))) :=
  (Eq.symm (e12526 (b x ((s x y)*(L y z u))) (s (x*(L y z (T u x))) (x*y)) (s x ((s x (L y z (T u x)))*y)) (Eq.symm (e19971 x y z u)) (e19983 x y z (T u x))))
theorem e19985 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (y*(b (L y z u) x))) = (b x ((s x y)*(L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e19953 x y z u))) (e19984 x y z u))
theorem e19986 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T (s x (y*(b (L y x z) x))) u) x) = (x*(T (a z x (L y x z)) u)) :=
  (Eq.trans (e13051 x (y*(b (L y x z) x)) u) (congrArg (fun j : X => (x*(T j u))) (Eq.symm (e19792 z x y))))
theorem e19987 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T (b x ((s x y)*(L y x z))) u) x) = (x*(T (a z x (L y x z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j u) x)) (e19985 x y x z))) (e19986 x y z u))
theorem e19988 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(T (a y x (L z x y)) u)) = (b (T (b (a y x z) (1:X)) u) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j u) x)) (e19925 x z y))) (e19987 x z y u)))
theorem e19989 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (L (b x (L x y z)) x u) (L x y z))*(K w (b (b (L (b x (L x y z)) x u) (L x y z)) x))) = (b (T (b (a u x (b x (L x y z))) (1:X)) w) x) :=
  (e19915 x u y z w (b (T (b (a u x (b x (L x y z))) (1:X)) w) x) (e19988 x u (b x (L x y z)) w))
theorem e19990 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (L (b x (L x y z)) x u) (L x y z))*(K w ((b (L x y z) (L (b x (L x y z)) x u))*x))) = (b (T (b (a u x (b x (L x y z))) (1:X)) w) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L (b x (L x y z)) x u) (L x y z))*j)) (e15069 w (L (b x (L x y z)) x u) (L x y z) x))) (e19989 x y z u w))
theorem e19991 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (L (b x (L x y z)) x u) (L x y z))*(K w (x*(s (L (b x (L x y z)) x u) (L x y z))))) = (b (T (b (a u x (b x (L x y z))) (1:X)) w) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L (b x (L x y z)) x u) (L x y z))*j)) (e19785 w x y z (L (b x (L x y z)) x u)))) (e19990 x y z u w))
theorem e19992 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (L (b x (L x y z)) x u) (L x y z))*(K w (x*(b (L x y z) (L (s (L x y z) x) x u))))) = (b (T (b (a u x (b x (L x y z))) (1:X)) w) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L (b x (L x y z)) x u) (L x y z))*(K w (x*j)))) (e19781 x (L x y z) x u))) (e19991 x y z u w))
theorem e19993 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (L (b x (L x y z)) x u) (L x y z))*(K w (x*(b (L x y z) (L (b x (L x y z)) x u))))) = (b (T (b (a u x (b x (L x y z))) (1:X)) w) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L (b x (L x y z)) x u) (L x y z))*(K w (x*(b (L x y z) (L j x u)))))) (e9021 x y z))) (e19992 x y z u w))
theorem e19994 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (L (b x (L x y z)) x u) (L x y z))*(K w ((a z y x)*(L (b x (L x y z)) x u)))) = (b (T (b (a u x (b x (L x y z))) (1:X)) w) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L (b x (L x y z)) x u) (L x y z))*j)) (e19911 w x y z (L (b x (L x y z)) x u)))) (e19993 x y z u w))
theorem e19995 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (T (b (a x y (b y (L y z u))) (1:X)) w) y) = ((b (L (b y (L y z u)) y x) (L y z u))*(1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L (b y (L y z u)) y x) (L y z u))*j)) (e19914 w u z y x))) (e19994 y z u x w)))
theorem e19996 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (T (b (a x y (b y (L y z u))) (1:X)) w) y) = (b (L (b y (L y z u)) y x) (L y z u)) :=
  (Eq.symm (e12439 (b (L (b y (L y z u)) y x) (L y z u)) ((b (L (b y (L y z u)) y x) (L y z u))*(1:X)) (b (T (b (a x y (b y (L y z u))) (1:X)) w) y) (Eq.symm (e11 (b (L (b y (L y z u)) y x) (L y z u)))) (e19995 x y z u w)))
theorem e19997 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (L x y z)) x u) (L x y z)) = (b (a x (b x (L x y z)) u) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e19779 u x y z (1:X)))) (e19996 u x y z (1:X))))
theorem e19998 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (L x y z)) x u) (L x y z)) = (x*(a u x (b x (L x y z)))) :=
  (Eq.symm (e12439 (x*(a u x (b x (L x y z)))) (b (a x (b x (L x y z)) u) x) (b (L (b x (L x y z)) x u) (L x y z)) (Eq.symm (e19763 x y z u)) (e19997 x y z u)))
theorem e19999 [Identities X] [FlexibleAll X] (x y z u w : X) : (R (b x (b (L (b x (L x y z)) x u) (L x y z))) w u) = (a u x (L (b x (L x y z)) x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j w u)) (e19794 u x y z))) (e18778 u x (L (b x (L x y z)) x u) w))
theorem e20000 [Identities X] [FlexibleAll X] (x y z u w : X) : (R (b x (x*(a y x (b x (L x z u))))) w y) = (a y x (L (b x (L x z u)) x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (b x j) w y)) (e19998 x z u y))) (e19999 x z u y w))
theorem e20001 [Identities X] [FlexibleAll X] (x y z u w : X) : (R (a x y (b y (L y z u))) w x) = (a x y (L (b y (L y z u)) y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j w x)) (e9 y (a x y (b y (L y z u)))))) (e20000 y x z u w))
theorem e20002 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (L (b y (L y z u)) y x)) = (a x y (b y (L y z u))) :=
  (Eq.symm (e19761 (a x y (b y (L y z u))) x (a x y (L (b y (L y z u)) y x)) (e20001 x y z u (1:X))))
theorem e20003 [Identities X] [FlexibleAll X] (x y z : X) : (((L x y z)*y)*(a z y (L x y z))) = ((K (L x y z) y)*(y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (L x y z) y)*j)) (e18242 y x z))) (e12831 (L x y z) y (a z y (L x y z)))))
theorem e20004 [Identities X] [FlexibleAll X] (x y z : X) : (((L x y z)*y)*(a z y (L x y z))) = ((K x y)*(y*x)) :=
  (Eq.trans (e20003 x y z) (congrArg (fun j : X => (j*(y*x))) (e9109 x y z)))
theorem e20005 [Identities X] (x y z : X) : ((K x y)*(y*x)) = z → (x*y) = z :=
  fun h1 => (e12593 (x*y) (y*x) z (Eq.trans (congrArg (fun j : X => (j*(y*x))) (Eq.symm (e12511 x y))) h1))
theorem e20006 [Identities X] [FlexibleAll X] (x y z u : X) : (((L x y z)*y)*(a z y (L x y z))) = u → (x*y) = u :=
  fun h1 => (e20005 x y u (Eq.trans (Eq.symm (e20004 x y z)) h1))
theorem e20007 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y z)*(y*(a z y (L x y z)))) = (x*y) :=
  (Eq.symm (e20006 x y z ((L x y z)*(y*(a z y (L x y z)))) (e17149 (L x y z) y z)))
theorem e20008 [Identities X] [FlexibleAll X] (x y z : X) : ((b (x*y) (s (x*(y*z)) z))*(z*(a (x*y) z (L (b z (L z y x)) z (x*y))))) = ((b z (L z y x))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*(a (x*y) z (L (b z (L z y x)) z (x*y)))))) (e17380 z y x))) (e20007 (b z (L z y x)) z (x*y)))
theorem e20009 [Identities X] [FlexibleAll X] (x y z : X) : ((b (x*y) (s (x*(y*z)) z))*(z*(a (x*y) z (b z (L z y x))))) = ((b z (L z y x))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (x*y) (s (x*(y*z)) z))*(z*j))) (e20002 (x*y) z y x))) (e20008 x y z))
theorem e20010 [Identities X] [FlexibleAll X] (x y z : X) : ((b (x*y) (s (x*(y*z)) z))*(z*(a (x*y) z (b z (L z y x))))) = (L z y x) :=
  (Eq.symm (e12439 (L z y x) ((b z (L z y x))*z) ((b (x*y) (s (x*(y*z)) z))*(z*(a (x*y) z (b z (L z y x))))) (Eq.symm (e6688 z y x)) (e20009 x y z)))
theorem e20011 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (x*y) (s (x*(b (L y z u) y)) (b (L y z u) (1:X))))*((b (L y z u) (1:X))*(a (x*y) (b (L y z u) (1:X)) (b (b (L y z u) (1:X)) (L (b (L y z u) (1:X)) y x))))) = (L (b (L y z u) (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (x*y) (s (x*j) (b (L y z u) (1:X))))*((b (L y z u) (1:X))*(a (x*y) (b (L y z u) (1:X)) (b (b (L y z u) (1:X)) (L (b (L y z u) (1:X)) y x)))))) (e3420 y z u))) (e20010 x y (b (L y z u) (1:X))))
theorem e20012 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (x*y) ((L x y (L y z u))*y))*((b (L y z u) (1:X))*(a (x*y) (b (L y z u) (1:X)) (b (b (L y z u) (1:X)) (L (b (L y z u) (1:X)) y x))))) = (L (b (L y z u) (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (x*y) j)*((b (L y z u) (1:X))*(a (x*y) (b (L y z u) (1:X)) (b (b (L y z u) (1:X)) (L (b (L y z u) (1:X)) y x)))))) (e19760 x y z u))) (e20011 x y z u))
theorem e20013 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x ((L y x (L x z u))*(b y x)))*((b (L x z u) (1:X))*(a (y*x) (b (L x z u) (1:X)) (b (b (L x z u) (1:X)) (L (b (L x z u) (1:X)) x y))))) = (L (b (L x z u) (1:X)) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((b (L x z u) (1:X))*(a (y*x) (b (L x z u) (1:X)) (b (b (L x z u) (1:X)) (L (b (L x z u) (1:X)) x y)))))) (e12773 y x x (L x z u)))) (e20012 y x z u))
theorem e20014 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x ((s x y)*(L y x (L x z u))))*((b (L x z u) (1:X))*(a (y*x) (b (L x z u) (1:X)) (b (b (L x z u) (1:X)) (L (b (L x z u) (1:X)) x y))))) = (L (b (L x z u) (1:X)) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x j)*((b (L x z u) (1:X))*(a (y*x) (b (L x z u) (1:X)) (b (b (L x z u) (1:X)) (L (b (L x z u) (1:X)) x y)))))) (e19478 y x (L x z u)))) (e20013 x y z u))
theorem e20015 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (L x x (L (b y x) z u)))*((b (L x z u) (1:X))*(a (y*x) (b (L x z u) (1:X)) (b (b (L x z u) (1:X)) (L (b (L x z u) (1:X)) x y))))) = (L (b (L x z u) (1:X)) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x j)*((b (L x z u) (1:X))*(a (y*x) (b (L x z u) (1:X)) (b (b (L x z u) (1:X)) (L (b (L x z u) (1:X)) x y)))))) (e19474 x y z u))) (e20014 x y z u))
theorem e20016 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x (L (b y x) z u))*((b (L x z u) (1:X))*(a (y*x) (b (L x z u) (1:X)) (b (b (L x z u) (1:X)) (L (b (L x z u) (1:X)) x y))))) = (L (b (L x z u) (1:X)) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((b (L x z u) (1:X))*(a (y*x) (b (L x z u) (1:X)) (b (b (L x z u) (1:X)) (L (b (L x z u) (1:X)) x y)))))) (e17218 x (L (b y x) z u)))) (e20015 x y z u))
theorem e20017 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (L y z u))*((b (L y z u) (1:X))*(a (x*y) (b (L y z u) (1:X)) (b (b (L y z u) (1:X)) (L (b (L y z u) (1:X)) y x))))) = (L (b (L y z u) (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((b (L y z u) (1:X))*(a (x*y) (b (L y z u) (1:X)) (b (b (L y z u) (1:X)) (L (b (L y z u) (1:X)) y x)))))) (e19457 y x z u))) (e20016 y x z u))
theorem e20018 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (L y z u))*((b (L y z u) (1:X))*(a (x*y) (b (L y z u) (1:X)) ((L y z u)*(L (b (L y z u) (1:X)) y x))))) = (L (b (L y z u) (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (L y z u))*((b (L y z u) (1:X))*(a (x*y) (b (L y z u) (1:X)) j)))) (e12872 (L y z u) y x))) (e20017 x y z u))
theorem e20019 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (L y z u))*((b (L y z u) (1:X))*(a (x*y) (b (L y z u) (1:X)) (L (y*(L (b y (1:X)) y x)) z u)))) = (L (b (L y z u) (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (L y z u))*((b (L y z u) (1:X))*(a (x*y) (b (L y z u) (1:X)) j)))) (e226 y z u y x))) (e20018 x y z u))
theorem e20020 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (L y z u))*((b (L y z u) (1:X))*(a (x*y) (b (L y z u) (1:X)) (L (a x y y) z u)))) = (L (b (L y z u) (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (L y z u))*((b (L y z u) (1:X))*(a (x*y) (b (L y z u) (1:X)) (L j z u))))) (e18842 y x))) (e20019 x y z u))
theorem e20021 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (L y z u))*((b (L y z u) (1:X))*(a (x*y) (b (L y z u) (1:X)) (a x y (L y z u))))) = (L (b (L y z u) (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (L y z u))*((b (L y z u) (1:X))*(a (x*y) (b (L y z u) (1:X)) j)))) (Eq.symm (e18815 x y z u)))) (e20020 x y z u))
theorem e20022 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (L y z u))*((b (L y z u) (1:X))*(1:X))) = (L (b (L y z u) (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (L y z u))*((b (L y z u) (1:X))*j))) (e19456 x y (b (L y z u) (1:X)) z u))) (e20021 x y z u))
theorem e20023 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (L y z u))*(b (L y z u) (1:X))) = (L (b (L y z u) (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (L y z u))*j)) (e11 (b (L y z u) (1:X))))) (e20022 x y z u))
theorem e20024 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (a u x (L x y z))) = (L (b (L x y z) (1:X)) x u) :=
  (e19450 u x (L x y z) (L (b (L x y z) (1:X)) x u) (e20023 u x y z))
theorem e20025 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L x y z) (1:X)) x u) = (b (L (L x y z) x u) (1:X)) :=
  (Eq.symm (e12526 (b (L (L x y z) x u) (1:X)) (b (L x y z) (a u x (L x y z))) (L (b (L x y z) (1:X)) x u) (Eq.symm (e19444 x y z u)) (e20024 x y z u)))
theorem e20026 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L x y z) (1:X)) (L x y z) u) = (L (b (L x y z) (1:X)) x (L u y z)) :=
  (e12439 (L (b (L x y z) (1:X)) (L x y z) u) (b (L (L x y z) x (L u y z)) (1:X)) (L (b (L x y z) (1:X)) x (L u y z)) (e19441 x y z u) (e20025 x y z (L u y z)))
theorem e20027 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K z y)) = u → x = u :=
  fun h1 => (e13217 x y (b z (1:X)) u (Eq.trans (congrArg (fun j : X => (L x y j)) (e12487 y z)) h1))
theorem e20028 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (T z y)) = u → (L x y z) = u :=
  fun h1 => (e20027 (L x y z) y z u (Eq.trans (e16793 x y z y) h1))
theorem e20029 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (b y (z*y))) = u → (L x y z) = u :=
  fun h1 => (e20028 x y z u (Eq.trans (congrArg (fun j : X => (L x y j)) (e13 z y)) h1))
theorem e20030 [Identities X] [FlexibleAll X] (x y z : X) : (L x x (y*x)) = z → (L x x y) = z :=
  fun h1 => (e20029 x x y z (Eq.trans (e19496 x (y*x)) h1))
theorem e20031 [Identities X] [FlexibleAll X] (x y z : X) : (L x (b x (1:X)) (b y (1:X))) = z → (L x x y) = z :=
  fun h1 => (e20030 x y z (Eq.trans (Eq.symm (e17896 x y)) h1))
theorem e20032 [Identities X] [FlexibleAll X] (x y z : X) : (L x (b x (1:X)) y) = z → (L x x (b y (1:X))) = z :=
  fun h1 => (e20031 x (b y (1:X)) z (Eq.trans (congrArg (fun j : X => (L x (b x (1:X)) j)) (e12437 y)) h1))
theorem e20033 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T (b x (s x y)) z) u y) = (T (L (b y (1:X)) y x) z) :=
  (Eq.trans (e41 (b x (s x y)) z u y) (congrArg (fun j : X => (T j z)) (e17330 x y u)))
theorem e20034 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T (b x (s x y)) z) u y) = (L (T (b y (1:X)) z) y x) :=
  (Eq.symm (e12439 (L (T (b y (1:X)) z) y x) (T (L (b y (1:X)) y x) z) (L (T (b x (s x y)) z) u y) (e41 (b y (1:X)) z y x) (e20033 x y z u)))
theorem e20035 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b y z) (T u (b z y))) = (L x (b y z) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b y z) j)) (e12840 u z y))) (e5149 x (b y z) (T u (b z y)))))
theorem e20036 [Identities X] [FlexibleAll X] (x y z : X) : (L x (b y (b z y)) (T y z)) = (L x (b y (b z y)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b y (b z y)) j)) (e3145 y z))) (e20035 x y (b z y) y))
theorem e20037 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (s x (T y z))) (b y (b z y)) y) = (L (b (T y z) (1:X)) (T y z) x) :=
  (Eq.symm (e12526 (L (b (T y z) (1:X)) (T y z) x) (L (b x (s x (T y z))) (b y (b z y)) (T y z)) (L (b x (s x (T y z))) (b y (b z y)) y) (Eq.symm (e17330 x (T y z) (b y (b z y)))) (e20036 (b x (s x (T y z))) y z)))
theorem e20038 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (s x (T y z))) (b y (b z y)) y) = (L (T (b y (1:X)) z) (T y z) x) :=
  (Eq.trans (e20037 x y z) (congrArg (fun j : X => (L j (T y z) x)) (Eq.symm (e13229 y z))))
theorem e20039 [Identities X] [FlexibleAll X] (x y z : X) : (L (T (b x (s x y)) z) (b y (b z y)) y) = (L (T (b y (1:X)) z) (T y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b y (b z y)) y)) (Eq.symm (e13053 x y z)))) (e20038 x y z))
theorem e20040 [Identities X] [FlexibleAll X] (x y z : X) : (L (T (b x (1:X)) y) (T x y) z) = (L (T (b x (1:X)) y) x z) :=
  (Eq.symm (e12526 (L (T (b x (1:X)) y) x z) (L (T (b z (s z x)) y) (b x (b y x)) x) (L (T (b x (1:X)) y) (T x y) z) (Eq.symm (e20034 z x y (b x (b y x)))) (e20039 z x y)))
theorem e20041 [Identities X] [FlexibleAll X] (x y z : X) : (L (L (T (b x (1:X)) y) x z) x y) = (L (b y (b x y)) (T x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x y)) (e20040 x y z))) (e17679 x y (T x y) z))
theorem e20042 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (b y x)) (T y x) z) = (L (b x (b y x)) y z) :=
  (Eq.symm (e12526 (L (b x (b y x)) y z) (L (L (T (b y (1:X)) x) y z) y x) (L (b x (b y x)) (T y x) z) (Eq.symm (e17679 y x y z)) (e20041 y x z)))
theorem e20043 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (b y (z*y)) y) = u → (L x z y) = u :=
  fun h1 => (e12851 x z y u (Eq.trans (congrArg (fun j : X => (L x j y)) (e13 z y)) h1))
theorem e20044 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (s x (b y z))) (b y z) y) = (L (b z y) (b y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b y z) x)) (e164 y z))) (e17341 (b y z) (b y z) y x)))
theorem e20045 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (s x (T y z))) (b z (y*z)) z) = (L (b (y*z) z) (b z (y*z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (s x j)) (b z (y*z)) z)) (Eq.symm (e13 y z)))) (e20044 x z (y*z)))
theorem e20046 [Identities X] [FlexibleAll X] (x y z : X) : (L (T (b x (s x y)) z) (b z (y*z)) z) = (L (b (y*z) z) (b z (y*z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b z (y*z)) z)) (Eq.symm (e13053 x y z)))) (e20045 x y z))
theorem e20047 [Identities X] [FlexibleAll X] (x y z : X) : (L (T (b x (s x y)) z) y z) = (L (b (y*z) z) (b z (y*z)) x) :=
  (e20043 (T (b x (s x y)) z) z y (L (b (y*z) z) (b z (y*z)) x) (e20046 x y z))
theorem e20048 [Identities X] [FlexibleAll X] (x y z : X) : (L (T (b x (s x y)) z) y z) = (L (b z (b y z)) (b z (y*z)) x) :=
  (Eq.trans (e20047 x y z) (congrArg (fun j : X => (L j (b z (y*z)) x)) (e12765 y z)))
theorem e20049 [Identities X] [FlexibleAll X] (x y z : X) : (L (T (b x (s x y)) z) y z) = (L (b z (b y z)) (T y z) x) :=
  (Eq.trans (e20048 x y z) (congrArg (fun j : X => (L (b z (b y z)) j x)) (Eq.symm (e13 y z))))
theorem e20050 [Identities X] [FlexibleAll X] (x y z : X) : (L (T (b x (x*(b y x))) z) (b x y) z) = (L (b z (b (b x y) z)) (T (b x y) z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T (b x j) z) (b x y) z)) (e12762 x y))) (e20049 x (b x y) z))
theorem e20051 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (b (b y z) x)) (T (b y z) x) y) = (L (T (b z y) x) (b y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T j x) (b y z) x)) (e9 y (b z y)))) (e20050 y z x)))
theorem e20052 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (b (b y z) x)) (b y z) y) = (L (T (b z y) x) (b y z) x) :=
  (e12526 (L (b x (b (b y z) x)) (b y z) y) (L (b x (b (b y z) x)) (T (b y z) x) y) (L (T (b z y) x) (b y z) x) (Eq.symm (e20042 x (b y z) y)) (e20051 x y z))
theorem e20053 [Identities X] (x y z : X) : (((b x y)*(b y x))*(b (b x y) z)) = (z*(L (b z (b (b x y) z)) (b x y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x y)*j)*(b (b x y) z))) (e164 x y))) (e643 (b x y) (b x y) x z))
theorem e20054 [Identities X] [FlexibleAll X] (x y z : X) : (((b x y)*(b y x))*(b (b x y) z)) = (z*(L (T (b y x) z) (b x y) z)) :=
  (Eq.trans (e20053 x y z) (congrArg (fun j : X => (z*j)) (e20052 z x y)))
theorem e20055 [Identities X] [FlexibleAll X] (x y z : X) : ((L (b x y) (b y x) z)*z) = (((b y x)*(b x y))*(b (b y x) z)) :=
  (e12439 ((L (b x y) (b y x) z)*z) (z*(L (T (b x y) z) (b y x) z)) (((b y x)*(b x y))*(b (b y x) z)) (Eq.symm (e77 z (b x y) (b y x) z)) (e20054 y x z))
theorem e20056 [Identities X] [FlexibleAll X] (x y z : X) : ((L (b x y) (b y x) z)*z) = ((a x (b x y) y)*(b (b y x) z)) :=
  (Eq.trans (e20055 x y z) (congrArg (fun j : X => (j*(b (b y x) z))) (e19342 y x)))
theorem e20057 [Identities X] [FlexibleAll X] (x y : X) : (x*((b x y)*(b x y))) = (y*(b (b y x) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e17983 x y))) (e217 y (b x y) x)))
theorem e20058 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (y*z)) = (a x (b x (1:X)) (z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x (1:X)) j)) (e12464 z y))) (e17068 x (z*y) z))
theorem e20059 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (b x (b (b x (1:X)) (x*y)))) = z → (a x (b x (1:X)) y) = z :=
  fun h1 => (e17039 y x z (Eq.trans (Eq.symm (e12789 x y)) h1))
theorem e20060 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (x*y)) = z → (a x (b x (1:X)) y) = z :=
  fun h1 => (e20059 x y z (Eq.trans (e12793 (x*y) x) h1))
theorem e20061 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (y*x)) = z → (a x (b x (1:X)) y) = z :=
  fun h1 => (e20060 x y z (Eq.trans (e20058 x x y) h1))
theorem e20062 [Identities X] [FlexibleAll X] (x y : X) : (a x x (b (y*x) (1:X))) = (a x (b x (1:X)) y) :=
  (Eq.symm (e20061 x y (a x x (b (y*x) (1:X))) (e17154 x (y*x))))
theorem e20063 [Identities X] [FlexibleAll X] (x y : X) : (a x x (b (y*x) (1:X))) = (a x x (b y (1:X))) :=
  (Eq.symm (e12439 (a x x (b y (1:X))) (a x (b x (1:X)) y) (a x x (b (y*x) (1:X))) (Eq.symm (e17154 x y)) (e20062 x y)))
theorem e20064 [Identities X] [FlexibleAll X] (x y : X) : (a (b x y) (b x y) (b y (1:X))) = (a (b x y) (b x y) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b x y) (b x y) (b j (1:X)))) (e3 x y))) (e20063 (b x y) x))
theorem e20065 [Identities X] [FlexibleAll X] (x y : X) : (a (b x y) (b x y) (b x (1:X))) = (a y (b y x) x) :=
  (e12526 (a (b x y) (b x y) (b x (1:X))) (a (b x y) (b x y) (b y (1:X))) (a y (b y x) x) (Eq.symm (e20064 x y)) (e19341 x y))
theorem e20066 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x y) (b x y)) = (a y (b y x) x) :=
  (e17588 (b x y) x (a y (b y x) x) (e20065 x y))
theorem e20067 [Identities X] [FlexibleAll X] (x y z : X) : ((a x (b x y) (b x y))*(b (b x y) z)) = (b (b y (x*((b x y)*(b x y)))) z) :=
  (Eq.trans (e18772 x (b x y) z) (congrArg (fun j : X => (b j z)) (Eq.symm (e1253 y x (b x y)))))
theorem e20068 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (y*((b y x)*(b y x)))) z) = ((a x (b x y) y)*(b (b y x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b y x) z))) (e20066 y x))) (e20067 y x z)))
theorem e20069 [Identities X] [FlexibleAll X] (x y z : X) : ((a x (b x y) y)*(b (b y x) z)) = (b (b x (x*(b (b x y) (1:X)))) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x j) z)) (e20057 y x))) (e20068 x y z)))
theorem e20070 [Identities X] [FlexibleAll X] (x y z : X) : ((a x (b x y) y)*(b (b y x) z)) = (b (b (b x y) (1:X)) z) :=
  (Eq.trans (e20069 x y z) (congrArg (fun j : X => (b j z)) (e9 x (b (b x y) (1:X)))))
theorem e20071 [Identities X] [FlexibleAll X] (x y z : X) : ((L (b x y) (b y x) z)*z) = (b (b (b x y) (1:X)) z) :=
  (e12526 ((L (b x y) (b y x) z)*z) ((a x (b x y) y)*(b (b y x) z)) (b (b (b x y) (1:X)) z) (e20056 x y z) (e20070 x y z))
theorem e20072 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (b (b x y) (1:X)) (1:X)) (b (b x y) (1:X)) z) = (L (b x y) (b y x) (T z u)) :=
  (e12612 (L (b (b (b x y) (1:X)) (1:X)) (b (b x y) (1:X)) z) (T z u) (b (b (b x y) (1:X)) (T z u)) (L (b x y) (b y x) (T z u)) (e12934 (b (b x y) (1:X)) z u) (e20071 x y (T z u)))
theorem e20073 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x y) (b (b x y) (1:X)) z) = (L (b x y) (b y x) (T z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (b x y) (1:X)) z)) (e12437 (b x y)))) (e20072 x y z u))
theorem e20074 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x y) (b y x) (T z u)) = (L (b x y) (b x y) (b z (1:X))) :=
  (Eq.symm (e20032 (b x y) z (L (b x y) (b y x) (T z u)) (e20073 x y z u)))
theorem e20075 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x y) (b x y) (b z (1:X))) = (L (b x y) (b y x) z) :=
  (Eq.symm (e16795 (b x y) (b y x) z (1:X) (1:X) (L (b x y) (b x y) (b z (1:X))) (e20074 x y z (K (1:X) (1:X)))))
theorem e20076 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x y) (b x y) (L (b z (1:X)) u u)) = (L (b x y) (b y x) (L z u u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x y) (b x y) j)) (Eq.symm (e19279 z u)))) (e20075 x y (L z u u)))
theorem e20077 [Identities X] [FlexibleAll X] (x y z : X) : ((s (1:X) x)*(L x y z)) = (b x (L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L x y z))) (Eq.symm (e12528 x)))) (e16974 x y z))
theorem e20078 [Identities X] (x y z u w : X) : ((L (s (1:X) x) y z)*(L (b (L (s (1:X) x) y z) (1:X)) u w)) = (L ((s (1:X) x)*(L x u w)) y z) :=
  (Eq.trans (e226 (s (1:X) x) y z u w) (congrArg (fun j : X => (L ((s (1:X) x)*(L j u w)) y z)) (e97 (1:X) x)))
theorem e20079 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L (b x (1:X)) y z)*(L (b (L (s (1:X) x) y z) (1:X)) u w)) = (L ((s (1:X) x)*(L x u w)) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j y z)*(L (b (L (s (1:X) x) y z) (1:X)) u w))) (e12528 x))) (e20078 x y z u w))
theorem e20080 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L (b x (1:X)) y z)*(L (b (L (b x (1:X)) y z) (1:X)) u w)) = (L ((s (1:X) x)*(L x u w)) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (b x (1:X)) y z)*(L (b (L j y z) (1:X)) u w))) (e12528 x))) (e20079 x y z u w))
theorem e20081 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L (b x (1:X)) y z)*(L (R x (b y (1:X)) (b z (1:X))) u w)) = (L ((s (1:X) x)*(L x u w)) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (b x (1:X)) y z)*(L j u w))) (Eq.symm (e13119 x y z)))) (e20080 x y z u w))
theorem e20082 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (L (b x (1:X)) y z) (1:X)) (L x (L (b x (1:X)) y z) (b (L (b x (1:X)) y z) (1:X)))) = (x*(L (b x (1:X)) y z)) :=
  (e12526 (b (b (L (b x (1:X)) y z) (1:X)) (L x (L (b x (1:X)) y z) (b (L (b x (1:X)) y z) (1:X)))) ((L (b x (1:X)) y z)*x) (x*(L (b x (1:X)) y z)) (e12778 (L (b x (1:X)) y z) x) (e12797 x y z))
theorem e20083 [Identities X] [FlexibleAll X] (x y z : X) : (b (R x (b y (1:X)) (b z (1:X))) (L x (L (b x (1:X)) y z) (b (L (b x (1:X)) y z) (1:X)))) = (x*(L (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L x (L (b x (1:X)) y z) (b (L (b x (1:X)) y z) (1:X))))) (Eq.symm (e13119 x y z)))) (e20082 x y z))
theorem e20084 [Identities X] [FlexibleAll X] (x y z : X) : (b (R x (b y (1:X)) (b z (1:X))) (L x (L (b x (1:X)) y z) (R x (b y (1:X)) (b z (1:X))))) = (x*(L (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (b y (1:X)) (b z (1:X))) (L x (L (b x (1:X)) y z) j))) (Eq.symm (e13119 x y z)))) (e20083 x y z))
theorem e20085 [Identities X] [FlexibleAll X] (x y z : X) : (b (R x (b y (1:X)) (b z (1:X))) x) = (x*(L (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (b y (1:X)) (b z (1:X))) j)) (e12822 x (L (b x (1:X)) y z) (b y (1:X)) (b z (1:X))))) (e20084 x y z))
theorem e20086 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (R (L (b x (1:X)) y z) (b u (1:X)) (b w (1:X))) (L (b x (1:X)) y z)) = ((L (b x (1:X)) y z)*(L (R x (b y (1:X)) (b z (1:X))) u w)) :=
  (Eq.trans (e20085 (L (b x (1:X)) y z) u w) (congrArg (fun j : X => ((L (b x (1:X)) y z)*(L j u w))) (Eq.symm (e13119 x y z))))
theorem e20087 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (L (R (b x (1:X)) (b y (1:X)) (b z (1:X))) u w) (L (b x (1:X)) u w)) = ((L (b x (1:X)) u w)*(L (R x (b u (1:X)) (b w (1:X))) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L (b x (1:X)) u w))) (e168 (b x (1:X)) u w (b y (1:X)) (b z (1:X))))) (e20086 x u w y z))
theorem e20088 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L (b x (1:X)) y z)*(L (R x (b y (1:X)) (b z (1:X))) u w)) = (b (L (b (L x u w) (1:X)) y z) (L (b x (1:X)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j y z) (L (b x (1:X)) y z))) (e13120 x u w))) (e20087 x u w y z)))
theorem e20089 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (L (b (L x y z) (1:X)) u w) (L (b x (1:X)) u w)) = (L ((s (1:X) x)*(L x y z)) u w) :=
  (Eq.symm (e12526 (L ((s (1:X) x)*(L x y z)) u w) ((L (b x (1:X)) u w)*(L (R x (b u (1:X)) (b w (1:X))) y z)) (b (L (b (L x y z) (1:X)) u w) (L (b x (1:X)) u w)) (Eq.symm (e20081 x u w y z)) (e20088 x u w y z)))
theorem e20090 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (L (b (L x y z) (1:X)) u w) (L (b x (1:X)) u w)) = (L (b x (L x y z)) u w) :=
  (Eq.trans (e20089 x y z u w) (congrArg (fun j : X => (L j u w)) (e20077 x y z)))
theorem e20091 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x (L (b (L y z u) (1:X)) (b (L y z u) (1:X)) (L (b y (1:X)) x x)))*(L (b y (1:X)) x x)) = ((b (L y z u) (1:X))*(L (b y (L y z u)) x x)) :=
  (Eq.trans (e19241 x (b (L y z u) (1:X)) (L (b y (1:X)) x x)) (congrArg (fun j : X => ((b (L y z u) (1:X))*j)) (e20090 y z u x x)))
theorem e20092 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x (L (b (L y z u) (1:X)) (b (1:X) (L y z u)) (L y x x)))*(L (b y (1:X)) x x)) = ((b (L y z u) (1:X))*(L (b y (L y z u)) x x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x j)*(L (b y (1:X)) x x))) (e20076 (L y z u) (1:X) y x))) (e20091 x y z u))
theorem e20093 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x (L (b (L y z u) (1:X)) (L y z u) (L y x x)))*(L (b y (1:X)) x x)) = ((b (L y z u) (1:X))*(L (b y (L y z u)) x x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x (L (b (L y z u) (1:X)) j (L y x x)))*(L (b y (1:X)) x x))) (e10 (L y z u)))) (e20092 x y z u))
theorem e20094 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x (L (b (L y z u) (1:X)) y (L (L y x x) z u)))*(L (b y (1:X)) x x)) = ((b (L y z u) (1:X))*(L (b y (L y z u)) x x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x j)*(L (b y (1:X)) x x))) (e20026 y z u (L y x x)))) (e20093 x y z u))
theorem e20095 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x (b (L y z u) (1:X)))*(L (b y (1:X)) x x)) = ((b (L y z u) (1:X))*(L (b y (L y z u)) x x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x j)*(L (b y (1:X)) x x))) (e19349 y z u y x x))) (e20094 x y z u))
theorem e20096 [Identities X] [FlexibleAll X] (x y z u : X) : ((a (L x y z) u u)*(L (b x (1:X)) u u)) = ((b (L x y z) (1:X))*(L (b x (L x y z)) u u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b x (1:X)) u u))) (e17488 u (L x y z)))) (e20095 u x y z))
theorem e20097 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (L y z u))*(L (b x (1:X)) y y)) = ((b (L x z u) (1:X))*(L (b x (L x z u)) y y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b x (1:X)) y y))) (e18017 x z u y))) (e20096 x z u y))
theorem e20098 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y y) (a x y (L y z u))) = ((b (L x z u) (1:X))*(L (b x (L x z u)) y y)) :=
  (e12526 (b (L x y y) (a x y (L y z u))) ((a x y (L y z u))*(L (b x (1:X)) y y)) ((b (L x z u) (1:X))*(L (b x (L x z u)) y y)) (Eq.symm (e19348 x y (L y z u) y)) (e20097 x y z u))
theorem e20099 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (L (b x (L x y z)) u u)) = (b (L x u u) (a x u (L u y z))) :=
  (e12439 (b (L x y z) (L (b x (L x y z)) u u)) ((b (L x y z) (1:X))*(L (b x (L x y z)) u u)) (b (L x u u) (a x u (L u y z))) (Eq.symm (e19245 x y z y z u u)) (e20098 x u y z))
theorem e20100 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y z) (L (b x (L x y z)) u u)) = (b x (a (a x u u) y z)) :=
  (Eq.symm (e12439 (b x (a (a x u u) y z)) (b (L x u u) (a x u (L u y z))) (b (L x y z) (L (b x (L x y z)) u u)) (Eq.symm (e19244 x u y z)) (e20099 x y z u)))
theorem e20101 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (b x y) z u)*(b y x)) = ((b y x)*(L (b x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y x)*(L j z u))) (e12805 x y))) (e77 (b y x) (b x y) z u)))
theorem e20102 [Identities X] (x y z u w : X) : (x*(L (T y x) z u)) = w → ((L y z u)*x) = w :=
  fun h1 => (e12580 x (L y z u) w (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e41 y x z u))) h1))
theorem e20103 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b x y)*(L (b y x) z u)) = w → ((L (b y x) z u)*(b x y)) = w :=
  fun h1 => (e20102 (b x y) (b y x) z u w (Eq.trans (congrArg (fun j : X => ((b x y)*(L j z u))) (e12805 y x)) h1))
theorem e20104 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*(x*(L (b x (1:X)) y z))) = (L (b x (1:X)) y z) :=
  (Eq.symm (e12439 (L (b x (1:X)) y z) (L (L (b x (1:X)) y z) x (b x (1:X))) ((b x (1:X))*(x*(L (b x (1:X)) y z))) (Eq.symm (e12871 (b x (1:X)) y z x)) (e12529 x (L (b x (1:X)) y z))))
theorem e20105 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (1:X)) (L (b x (1:X)) y z)) = u → (x*(L (b x (1:X)) y z)) = u :=
  fun h1 => (e12442 (b x (1:X)) (x*(L (b x (1:X)) y z)) u (Eq.trans (congrArg (fun j : X => (b (b x (1:X)) j)) (e20104 x y z)) h1))
theorem e20106 [Identities X] [FlexibleAll X] (x y : X) : (x*(L (b x (1:X)) y y)) = (a (b x (1:X)) y y) :=
  (e20105 x y y (a (b x (1:X)) y y) (e19232 (b x (1:X)) y))
theorem e20107 [Identities X] [FlexibleAll X] (x y : X) : (x*(L (b x (1:X)) y y)) = (a y y x) :=
  (Eq.symm (e12439 (a y y x) (a (b x (1:X)) y y) (x*(L (b x (1:X)) y y)) (Eq.symm (e17686 x y)) (e20106 x y)))
theorem e20108 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (L x y z))*(L (b (L x y z) x) u u)) = (a u u (b x (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L x y z))*(L j u u))) (e5925 x y z))) (e20107 (b x (L x y z)) u))
theorem e20109 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (b (L x y z) x) u u)*(b x (L x y z))) = (a u u (b x (L x y z))) :=
  (e20103 x (L x y z) u u (a u u (b x (L x y z))) (e20108 x y z u))
theorem e20110 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b (L x y z) x)*u) (1:X)) = ((b u (1:X))*(b x (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*u) (1:X))) (e5925 x y z))) (e13108 (b x (L x y z)) u))
theorem e20111 [Identities X] [FlexibleAll X] (x y z u w : X) : (b ((L (b x (L x y z)) u w)*(b (L x y z) x)) (1:X)) = ((b (L (b x (L x y z)) u w) (1:X))*(b x (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e20101 x (L x y z) u w)))) (e20110 x y z (L (b x (L x y z)) u w)))
theorem e20112 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L (b x (L x y z)) u u)*(b (L x y z) x)) (1:X)) = ((L (b (b x (L x y z)) (1:X)) u u)*(b x (L x y z))) :=
  (Eq.trans (e20111 x y z u u) (congrArg (fun j : X => (j*(b x (L x y z)))) (Eq.symm (e19279 (b x (L x y z)) u))))
theorem e20113 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L (b x (L x y z)) u u)*(b (L x y z) x)) (1:X)) = ((L (b (L x y z) x) u u)*(b x (L x y z))) :=
  (Eq.trans (e20112 x y z u) (congrArg (fun j : X => ((L j u u)*(b x (L x y z)))) (e5925 x y z)))
theorem e20114 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L (b x (L x y z)) u u)*(b (L x y z) x)) (1:X)) = (a u u (b x (L x y z))) :=
  (Eq.symm (e12439 (a u u (b x (L x y z))) ((L (b (L x y z) x) u u)*(b x (L x y z))) (b ((L (b x (L x y z)) u u)*(b (L x y z) x)) (1:X)) (Eq.symm (e20109 x y z u)) (e20113 x y z u)))
theorem e20115 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b (L x y z) x)*(L (b x (L x y z)) u u)) (1:X)) = (a u u (b x (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e20101 x (L x y z) u u))) (e20114 x y z u))
theorem e20116 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b (L x y z) (L (b x (L x y z)) u u))) (1:X)) = (a u u (b x (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e18992 x y z y z u u))) (e20115 x y z u))
theorem e20117 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b x (a (a x y y) z u))) (1:X)) = (a y y (b x (L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (1:X))) (e20100 x z u y))) (e20116 x z u y))
theorem e20118 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (b y (L y z u))) = (b (a (a y x x) z u) (1:X)) :=
  (Eq.symm (e12526 (b (a (a y x x) z u) (1:X)) (b (y*(b y (a (a y x x) z u))) (1:X)) (a x x (b y (L y z u))) (Eq.symm (e13058 y (a (a y x x) z u) (1:X))) (e20117 y x z u)))
theorem e20119 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (L x y z)) u u) = (a (a x u u) y z) :=
  (e19203 u (b x (L x y z)) (a (a x u u) y z) (e20118 u x y z))
theorem e20120 [Identities X] [FlexibleAll X] (x y z : X) : (a (a (x*y) z z) y x) = (a (a y y x) z z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z z)) (e19202 x y))) (e20119 (x*y) y x z)))
theorem e20121 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x y y) z) = u → (s z (a x y y)) = u :=
  fun h1 => (e13441 u (a x y y) z (Eq.trans (e17798 u x y) (Eq.symm h1)))
theorem e20122 [Identities X] [FlexibleAll X] (x y z : X) : (s x (a y z z)) = ((a z z y)*x) :=
  (e20121 y z x ((a z z y)*x) (e18161 y z x))
theorem e20123 [Identities X] [FlexibleAll X] (x y z u w : X) : (b ((a x x y)*(z*(u*(a y x x)))) (z*u)) = w → (a z u (a y x x)) = w :=
  fun h1 => (e17497 z u (a y x x) w (Eq.trans (congrArg (fun j : X => (b j (z*u))) (e20122 (z*(u*(a y x x))) y x)) h1))
theorem e20124 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L y z u)) = (R (a x x y) z u) :=
  (Eq.symm (e12526 (R (a x x y) z u) (a x x (R y z u)) (a x x (L y z u)) (Eq.symm (e17620 x y z u)) (e18594 x y z u)))
theorem e20125 [Identities X] [FlexibleAll X] (x y : X) : (x*(y*(b (x*y) (1:X)))) = (a y y (b x (1:X))) :=
  (e12526 (x*(y*(b (x*y) (1:X)))) (a y (b y (1:X)) x) (a y y (b x (1:X))) (e17417 x y) (e17154 y x))
theorem e20126 [Identities X] [FlexibleAll X] (x y : X) : (x*(y*(b (x*y) (1:X)))) = (a x y y) :=
  (e12526 (x*(y*(b (x*y) (1:X)))) (a y y (b x (1:X))) (a x y y) (e20125 x y) (e17488 y x))
theorem e20127 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (x*y) (b (z*(u*(b (z*u) (1:X)))) (x*y))) x y) = ((z*(u*(b (z*u) (1:X))))*(R (a z u (b (z*u) (1:X))) x y)) :=
  (Eq.trans (e18731 x y (z*(u*(b (z*u) (1:X))))) (congrArg (fun j : X => ((z*(u*(b (z*u) (1:X))))*(R j x y))) (e15558 z u (1:X))))
theorem e20128 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (x*y) (b (a z u u) (x*y))) x y) = ((z*(u*(b (z*u) (1:X))))*(R (a z u (b (z*u) (1:X))) x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b (x*y) (b j (x*y))) x y)) (e20126 z u))) (e20127 x y z u))
theorem e20129 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (x*y) ((a z z u)*(x*y))) x y) = ((u*(z*(b (u*z) (1:X))))*(R (a u z (b (u*z) (1:X))) x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b (x*y) j) x y)) (e18161 u z (x*y)))) (e20128 x y u z))
theorem e20130 [Identities X] [FlexibleAll X] (x y z u : X) : (a (T (a x x y) (z*u)) z u) = ((y*(x*(b (y*x) (1:X))))*(R (a y x (b (y*x) (1:X))) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z u)) (Eq.symm (e13 (a x x y) (z*u))))) (e20129 z u x y))
theorem e20131 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(y*(b (x*y) (1:X))))*(R (a x y (b (x*y) (1:X))) z u)) = (a (a y y x) z u) :=
  (Eq.symm (e12526 (a (a y y x) z u) (a (T (a y y x) (z*u)) z u) ((x*(y*(b (x*y) (1:X))))*(R (a x y (b (x*y) (1:X))) z u)) (Eq.symm (e18725 (a y y x) z u)) (e20130 y x z u)))
theorem e20132 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y y)*(R (a x y (b (x*y) (1:X))) z u)) = (a (a y y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (a x y (b (x*y) (1:X))) z u))) (e20126 x y))) (e20131 x y z u))
theorem e20133 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y y)*(R (a y y x) z u)) = (a (a y y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y y)*(R j z u))) (e19846 x y))) (e20132 x y z u))
theorem e20134 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y y)*(a y y (L x z u))) = (a (a y y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y y)*j)) (Eq.symm (e20124 y x z u)))) (e20133 x y z u))
theorem e20135 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(a (a x x y) z u)) = (a x x (L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*j)) (e20134 y x z u))) (e18162 x y (a x x (L y z u))))
theorem e20136 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b (a x x y) (a x x (L y z u))) w (a x x y)) = (b (a x x y) (L (a x x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (a x x y) j) w (a x x y))) (Eq.symm (e17590 x y z u)))) (e17007 (a x x y) z u w))
theorem e20137 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b (a x x y) (a x x (L y z u))) w (a x x y)) = (b (a x x y) (a x x (L y z u))) :=
  (Eq.trans (e20136 x y z u w) (congrArg (fun j : X => (b (a x x y) j)) (Eq.symm (e17590 x y z u))))
theorem e20138 [Identities X] [FlexibleAll X] (x y z u w : X) : (L ((a x y y)*(a y y (L x z u))) w (a y y x)) = (b (a y y x) (a y y (L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j w (a y y x))) (e18281 y x (a y y (L x z u))))) (e20137 y x z u w))
theorem e20139 [Identities X] [FlexibleAll X] (x y z u w : X) : (L ((a x y y)*(a y y (L x z u))) w (a y y x)) = ((a x y y)*(a y y (L x z u))) :=
  (Eq.symm (e12439 ((a x y y)*(a y y (L x z u))) (b (a y y x) (a y y (L x z u))) (L ((a x y y)*(a y y (L x z u))) w (a y y x)) (Eq.symm (e18281 y x (a y y (L x z u)))) (e20138 x y z u w)))
theorem e20140 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (((a x x y)*z)*((a y x x)*(a x x (L y u w)))) = v5 → ((a x x y)*(z*((a y x x)*(a x x (L y u w))))) = v5 :=
  fun h1 => (e13194 (a x x y) z ((a y x x)*(a x x (L y u w))) v5 (Eq.trans (congrArg (fun j : X => (((a x x y)*z)*j)) (e20139 y x u w z)) h1))
theorem e20141 [Identities X] [FlexibleAll X] (x y z : X) : (s x (a y z z)) = (b (a y z z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e17797 y z (b (a y z z) x)))) (e451 x (a y z z)))
theorem e20142 [Identities X] [FlexibleAll X] (x y : X) : (b (b x y) (s (b x y) x)) = (b y (s y x)) :=
  (Eq.symm (e12526 (b y (s y x)) (L (b x (1:X)) x (b x y)) (b (b x y) (s (b x y) x)) (Eq.symm (e12727 x y)) (e12728 x (b x y))))
theorem e20143 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(R (b x (s x y)) z u)) = (x*(y*(R (b y (1:X)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(R j z u))) (e12728 y x))) (e284 x y (b y (1:X)) z u))
theorem e20144 [Identities X] [FlexibleAll X] (x y z u : X) : (((s x y)*y)*(R (b (s x y) (s (s x y) y)) z u)) = (x*(L (R (b y (1:X)) z u) y (b y x))) :=
  (Eq.symm (e12439 (x*(L (R (b y (1:X)) z u) y (b y x))) ((s x y)*(y*(R (b y (1:X)) z u))) (((s x y)*y)*(R (b (s x y) (s (s x y) y)) z u)) (e14662 x (R (b y (1:X)) z u) y) (e20143 (s x y) y z u)))
theorem e20145 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(R (b (s x y) (s (s x y) y)) z u)) = (x*(L (R (b y (1:X)) z u) y (b y x))) :=
  (e12650 x y (R (b (s x y) (s (s x y) y)) z u) (x*(L (R (b y (1:X)) z u) y (b y x))) (e20144 x y z u))
theorem e20146 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(R (b (b y x) (s (b y x) y)) z u)) = (x*(L (R (b y (1:X)) z u) y (b y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(R j z u))) (e15666 x y y))) (e20145 x y z u))
theorem e20147 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(R (b x (s x y)) z u)) = (x*(L (R (b y (1:X)) z u) y (b y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(R j z u))) (e20142 y x))) (e20146 x y z u))
theorem e20148 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x y)*(y*(R (b y (1:X)) z u))) = (x*(R (b x (s x y)) z u)) :=
  (e12439 ((s x y)*(y*(R (b y (1:X)) z u))) (x*(L (R (b y (1:X)) z u) y (b y x))) (x*(R (b x (s x y)) z u)) (Eq.symm (e14662 x (R (b y (1:X)) z u) y)) (e20147 x y z u))
theorem e20149 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (a x y y) z)*((a x y y)*(R (b (a x y y) (1:X)) u w))) = (z*(R (b z (s z (a x y y))) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((a x y y)*(R (b (a x y y) (1:X)) u w)))) (e20141 z x y))) (e20148 z (a x y y) u w))
theorem e20150 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (a x y y) z)*((a x y y)*(R (b (a x y y) (1:X)) u w))) = (z*(R (b z (b (a x y y) z)) u w)) :=
  (Eq.trans (e20149 x y z u w) (congrArg (fun j : X => (z*(R (b z j) u w))) (e20141 z x y)))
theorem e20151 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (a x y y) z)*((a x y y)*(R (a y y x) u w))) = (z*(R (b z (b (a x y y) z)) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (a x y y) z)*((a x y y)*(R j u w)))) (e17490 x y))) (e20150 x y z u w))
theorem e20152 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (a x y y) z)*((a x y y)*(a y y (R x u w)))) = (z*(R (b z (b (a x y y) z)) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (a x y y) z)*((a x y y)*j))) (Eq.symm (e17620 y x u w)))) (e20151 x y z u w))
theorem e20153 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x y)*z)*((a y x x)*(a x x (R y u w)))) = (z*(R (b z (b (a y x x) z)) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((a y x x)*(a x x (R y u w))))) (e18161 y x z))) (e20152 y x z u w))
theorem e20154 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x y)*z)*((a y x x)*(a x x (R y u w)))) = (z*(R (b z ((a x x y)*z)) u w)) :=
  (Eq.trans (e20153 x y z u w) (congrArg (fun j : X => (z*(R (b z j) u w))) (e18161 y x z)))
theorem e20155 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x y)*z)*((a y x x)*(a x x (R y u w)))) = (z*(R (T (a x x y) z) u w)) :=
  (Eq.trans (e20154 x y z u w) (congrArg (fun j : X => (z*(R j u w))) (Eq.symm (e13 (a x x y) z))))
theorem e20156 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x y)*z)*((a y x x)*(a x x (R y u w)))) = (z*(R (a x x y) u w)) :=
  (Eq.trans (e20155 x y z u w) (congrArg (fun j : X => (z*(R j u w))) (e17208 x y z)))
theorem e20157 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x y)*z)*((a y x x)*(a x x (R y u w)))) = (z*(a x x (R y u w))) :=
  (Eq.trans (e20156 x y z u w) (congrArg (fun j : X => (z*j)) (Eq.symm (e17620 x y u w))))
theorem e20158 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x y)*z)*((a y x x)*(a x x (L y u w)))) = (z*(a x x (R y u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((a x x y)*z)*((a y x x)*j))) (e18594 x y u w))) (e20157 x y z u w))
theorem e20159 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x y)*z)*((a y x x)*(a x x (L y u w)))) = (z*(a x x (L y u w))) :=
  (Eq.trans (e20158 x y z u w) (congrArg (fun j : X => (z*j)) (e18594 x y u w)))
theorem e20160 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x x y)*(z*((a y x x)*(a x x (L y u w))))) = (z*(a x x (L y u w))) :=
  (e20140 x y z u w (z*(a x x (L y u w))) (e20159 x y z u w))
theorem e20161 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x x y)*(z*(a (a x x y) u w))) = (z*(a x x (L y u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x x y)*(z*j))) (e20134 y x u w))) (e20160 x y z u w))
theorem e20162 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(a y y z))*(a (a y y z) u w)) = ((a y y z)*(x*(a (a y y z) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a (a y y z) u w))) (e18732 y z x))) (e13155 (a y y z) x u w))
theorem e20163 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y z)*(L u z (K x y))) = w → (u*(a x y z)) = w :=
  fun h1 => (e12580 (a x y z) u w (Eq.trans (congrArg (fun j : X => ((a x y z)*j)) (Eq.symm (e15531 u z x y))) h1))
theorem e20164 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y z)*((T u (a x y z))*x)) = ((u*(a x y z))*x) :=
  (Eq.symm (e17073 (a x y z) u x ((a x y z)*((T u (a x y z))*x)) (e18779 x y z (T u (a x y z)))))
theorem e20165 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y z)*((L u z (K x y))*x)) = ((u*(a x y z))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y z)*(j*x))) (Eq.symm (e15531 u z x y)))) (e20164 x y z u))
theorem e20166 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y z)*(L (u*x) z (K x y))) = ((u*(a x y z))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y z)*j)) (Eq.symm (e19073 u x z y)))) (e20165 x y z u))
theorem e20167 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(a y z u))*y) = ((x*y)*(a y z u)) :=
  (Eq.symm (e20163 y z u (x*y) ((x*(a y z u))*y) (e20166 y z u x)))
theorem e20168 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((x*y)*(a y z u)) ((x*((a y z u)*y))*y)) = (L y (a y z u) x) :=
  (Eq.symm (Eq.trans (e17888 y (a y z u) x) (congrArg (fun j : X => (b j ((x*((a y z u)*y))*y))) (e20167 x y z u))))
theorem e20169 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((x*y)*(a y z u)) ((x*(y*(a y z u)))*y)) = (L y (a y z u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*(a y z u)) ((x*j)*y))) (e8514 y z u))) (e20168 x y z u))
theorem e20170 [Identities X] [FlexibleAll X] (x y z u w : X) : (b ((x*(a y y z))*(a (a y y z) u w)) ((x*((a y y z)*(a (a y y z) u w)))*(a y y z))) = (a y y (L z (a (a y y z) u w) x)) :=
  (Eq.symm (e12439 (a y y (L z (a (a y y z) u w) x)) (L (a y y z) (a (a y y z) u w) x) (b ((x*(a y y z))*(a (a y y z) u w)) ((x*((a y y z)*(a (a y y z) u w)))*(a y y z))) (e17590 y z (a (a y y z) u w) x) (e20169 x (a y y z) u w)))
theorem e20171 [Identities X] [FlexibleAll X] (x y z u w : X) : (b ((a x x y)*(z*(a (a x x y) u w))) ((z*((a x x y)*(a (a x x y) u w)))*(a x x y))) = (a x x (L y (a (a x x y) u w) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((z*((a x x y)*(a (a x x y) u w)))*(a x x y)))) (e20162 z x y u w))) (e20170 z x y u w))
theorem e20172 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (x*(a y y (L z u w))) ((x*((a y y z)*(a (a y y z) u w)))*(a y y z))) = (a y y (L z (a (a y y z) u w) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*((a y y z)*(a (a y y z) u w)))*(a y y z)))) (e20161 y z x u w))) (e20171 y z x u w))
theorem e20173 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (x*(a y y (L z u w))) ((x*(a y y (L z u w)))*(a y y z))) = (a y y (L z (a (a y y z) u w) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(a y y (L z u w))) ((x*j)*(a y y z)))) (e20135 y z u w))) (e20172 x y z u w))
theorem e20174 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (L y (a (a x x y) z u) w)) = (a x x y) :=
  (Eq.symm (e12442 (w*(a x x (L y z u))) (a x x y) (a x x (L y (a (a x x y) z u) w)) (e20173 w x y z u)))
theorem e20175 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (a x y (L y z u)) w) = ((a y y (L x z u))*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j w)) (e18017 x z u y))) (e18161 (L x z u) y w))
theorem e20176 [Identities X] [FlexibleAll X] (x y z u : X) : ((R (a x x y) z u)*(a y x x)) = (a (a x x y) z u) :=
  (e18837 y x (R (a x x y) z u) (a (a x x y) z u) (e20133 y x z u))
theorem e20177 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (x*(R (b x (1:X)) y z)) u w) = (a (b (y*z) (b (L x u w) (y*z))) y z) :=
  (e12439 (L (x*(R (b x (1:X)) y z)) u w) ((L x u w)*(R (b (L x u w) (1:X)) y z)) (a (b (y*z) (b (L x u w) (y*z))) y z) (Eq.symm (e288 x u w y z)) (e18731 y z (L x u w)))
theorem e20178 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L ((R (b (a x y y) (1:X)) z u)*(a x y y)) w v5) = (a (b (z*u) (b (L (a x y y) w v5) (z*u))) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j w v5)) (e17799 x y (R (b (a x y y) (1:X)) z u)))) (e20177 (a x y y) z u w v5))
theorem e20179 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L ((R (a x x y) z u)*(a y x x)) w v5) = (a (b (z*u) (b (L (a y x x) w v5) (z*u))) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((R j z u)*(a y x x)) w v5)) (e17490 y x))) (e20178 y x z u w v5))
theorem e20180 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (b (x*y) (b (L (a z u u) w v5) (x*y))) x y) = (L (a (a u u z) x y) w v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j w v5)) (e20176 u z x y))) (e20179 u z x y w v5)))
theorem e20181 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (b (x*y) (b (a z u (L u w v5)) (x*y))) x y) = (L (a (a u u z) x y) w v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b (x*y) (b j (x*y))) x y)) (Eq.symm (e18815 z u w v5)))) (e20180 x y z u w v5))
theorem e20182 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (b (x*y) ((a z z (L u w v5))*(x*y))) x y) = (L (a (a z z u) x y) w v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b (x*y) j) x y)) (e20175 u z w v5 (x*y)))) (e20181 x y u z w v5))
theorem e20183 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (T (a x x (L y z u)) (w*v5)) w v5) = (L (a (a x x y) w v5) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j w v5)) (Eq.symm (e13 (a x x (L y z u)) (w*v5))))) (e20182 w v5 x y z u))
theorem e20184 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (a x x (L y z u)) w v5) = (L (a (a x x y) w v5) z u) :=
  (e12526 (a (a x x (L y z u)) w v5) (a (T (a x x (L y z u)) (w*v5)) w v5) (L (a (a x x y) w v5) z u) (Eq.symm (e18725 (a x x (L y z u)) w v5)) (e20183 x y z u w v5))
theorem e20185 [Identities X] [FlexibleAll X] (x y z : X) : (b ((a x y y)*z) (1:X)) = ((b z (1:X))*(a y y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*z) (1:X))) (e17489 y x))) (e13108 (a y y x) z))
theorem e20186 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (R (a x x y) z u) (1:X))*(a x x y)) = (b (a (a x x y) z u) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e20133 y x z u))) (e20185 y x (R (a x x y) z u))))
theorem e20187 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (a x x (L y z u)) (1:X))*(a x x y)) = (b (a (a x x y) z u) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j (1:X))*(a x x y))) (Eq.symm (e20124 x y z u)))) (e20186 x y z u))
theorem e20188 [Identities X] [FlexibleAll X] (x y z u : X) : (((a (L x y z) u u)*(1:X))*(a u u x)) = (b (a (a u u x) y z) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a u u x))) (e18281 u (L x y z) (1:X)))) (e20187 u x y z))
theorem e20189 [Identities X] [FlexibleAll X] (x y z u : X) : (((a x y (L y z u))*(1:X))*(a y y x)) = (b (a (a y y x) z u) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*(1:X))*(a y y x))) (e18017 x z u y))) (e20188 x z u y))
theorem e20190 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (L y z u))*(a y y x)) = (b (a (a y y x) z u) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a y y x))) (e11 (a x y (L y z u))))) (e20189 x y z u))
theorem e20191 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a (a x x y) z u) (1:X)) = (a (a y x x) z u) :=
  (Eq.symm (e12526 (a (a y x x) z u) ((a y x (L x z u))*(a x x y)) (b (a (a x x y) z u) (1:X)) (Eq.symm (e18738 y x z u)) (e20190 y x z u)))
theorem e20192 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (a x x (L y (a (a x x y) z u) (b w (1:X)))) z u) = (L (a (a x x y) z u) (b (a (a x x y) z u) (1:X)) w) :=
  (Eq.symm (e12439 (L (a (a x x y) z u) (b (a (a x x y) z u) (1:X)) w) (L (a (a x x y) z u) (a (a x x y) z u) (b w (1:X))) (a (a x x (L y (a (a x x y) z u) (b w (1:X)))) z u) (e17338 (a (a x x y) z u) w) (e20184 x y (a (a x x y) z u) (b w (1:X)) z u)))
theorem e20193 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (a x x (L y (a (a x x y) z u) (b w (1:X)))) z u) = (L (a (a x x y) z u) (a (a y x x) z u) w) :=
  (Eq.trans (e20192 x y z u w) (congrArg (fun j : X => (L (a (a x x y) z u) j w)) (e20191 x y z u)))
theorem e20194 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (a x x (L y (a (a x x y) z u) (b w (1:X)))) z u) = (a (a x x (L y (a (a y x x) z u) w)) z u) :=
  (Eq.symm (e12439 (a (a x x (L y (a (a y x x) z u) w)) z u) (L (a (a x x y) z u) (a (a y x x) z u) w) (a (a x x (L y (a (a x x y) z u) (b w (1:X)))) z u) (e20184 x y (a (a y x x) z u) w z u) (e20193 x y z u w)))
theorem e20195 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (a x x (L y (a (a y x x) z u) w)) z u) = (a (a x x y) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z u)) (e20174 x y z u (b w (1:X))))) (e20194 x y z u w)))
theorem e20196 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((T x (a y z z))*(T u x)) (b (a y z z) (u*(x*(a y z z))))) = (a (a y z z) x (T u x)) :=
  (Eq.symm (Eq.trans (e18358 (a y z z) x (T u x)) (congrArg (fun j : X => (b ((T x (a y z z))*(T u x)) (b (a y z z) j))) (e18606 x y z u))))
theorem e20197 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(T y x)) (b (a z u u) (y*(x*(a z u u))))) = (a (a z u u) x (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*(T y x)) (b (a z u u) (y*(x*(a z u u)))))) (e17798 x z u))) (e20196 x z u y))
theorem e20198 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) (b (a z u u) (x*(y*(a z u u))))) = (a (a z u u) y (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (a z u u) (x*(y*(a z u u)))))) (e23 y x))) (e20197 y x z u))
theorem e20199 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) ((a z z u)*(x*(y*(a u z z))))) = (a (a u z z) y (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e18161 u z (x*(y*(a u z z)))))) (e20198 x y u z))
theorem e20200 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) ((a z z u)*(x*(y*(a u z z))))) = (a (a u z z) y x) :=
  (Eq.symm (e12439 (a (a u z z) y x) (a (a u z z) y (T x y)) (b (x*y) ((a z z u)*(x*(y*(a u z z))))) (Eq.symm (e19175 (a u z z) y x)) (e20199 x y z u)))
theorem e20201 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*((T y (b x (1:X)))*(L x z u))) = ((y*(b x (1:X)))*(L x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((y*(b x (1:X)))*(L j z u))) (e12707 x (T y (b x (1:X)))))) (e495 y (b x (1:X)) x z u)))
theorem e20202 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*(T (y*(L x z u)) (b x (1:X)))) = ((y*(b x (1:X)))*(L x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (Eq.symm (e16915 y x z u)))) (e20201 x y z u))
theorem e20203 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(L y z u))*(b y (1:X))) = ((x*(b y (1:X)))*(L y z u)) :=
  (e12580 (b y (1:X)) (x*(L y z u)) ((x*(b y (1:X)))*(L y z u)) (e20202 y x z u))
theorem e20204 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(b (y*(z*(b (y*z) (1:X)))) (1:X)))*(L (y*(z*(b (y*z) (1:X)))) u w)) = ((x*(L (y*(z*(b (y*z) (1:X)))) u w))*(a y z (b (y*z) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(L (y*(z*(b (y*z) (1:X)))) u w))*j)) (e15558 y z (1:X)))) (e20203 x (y*(z*(b (y*z) (1:X)))) u w)))
theorem e20205 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(b (y*(z*(b (y*z) (1:X)))) (1:X)))*(L (y*(z*(b (y*z) (1:X)))) u w)) = ((x*(L (a y z z) u w))*(a y z (b (y*z) (1:X)))) :=
  (Eq.trans (e20204 x y z u w) (congrArg (fun j : X => ((x*(L j u w))*(a y z (b (y*z) (1:X))))) (e20126 y z)))
theorem e20206 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(b (y*(z*(b (y*z) (1:X)))) (1:X)))*(L (y*(z*(b (y*z) (1:X)))) u w)) = ((x*(a y z (L z u w)))*(a y z (b (y*z) (1:X)))) :=
  (Eq.trans (e20205 x y z u w) (congrArg (fun j : X => ((x*j)*(a y z (b (y*z) (1:X))))) (Eq.symm (e18815 y z u w))))
theorem e20207 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(b (y*(z*(b (y*z) (1:X)))) (1:X)))*(L (y*(z*(b (y*z) (1:X)))) u w)) = ((x*(a y z (L z u w)))*(a z z y)) :=
  (Eq.trans (e20206 x y z u w) (congrArg (fun j : X => ((x*(a y z (L z u w)))*j)) (e19846 y z)))
theorem e20208 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(b (a y z z) (1:X)))*(L (y*(z*(b (y*z) (1:X)))) u w)) = ((x*(a y z (L z u w)))*(a z z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(b j (1:X)))*(L (y*(z*(b (y*z) (1:X)))) u w))) (e20126 y z))) (e20207 x y z u w))
theorem e20209 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(a y y z))*(L (z*(y*(b (z*y) (1:X)))) u w)) = ((x*(a z y (L y u w)))*(a y y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(L (z*(y*(b (z*y) (1:X)))) u w))) (e17490 z y))) (e20208 x z y u w))
theorem e20210 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(a y z (L z u w)))*(a z z y)) = ((x*(a z z y))*(L (a y z z) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(a z z y))*(L j u w))) (e20126 y z))) (e20209 x z y u w)))
theorem e20211 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(a y z (L z u w)))*(a z z y)) = ((x*(a z z y))*(a y z (L z u w))) :=
  (Eq.trans (e20210 x y z u w) (congrArg (fun j : X => ((x*(a z z y))*j)) (Eq.symm (e18815 y z u w))))
theorem e20212 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(R (b x (b (a y y z) x)) u w))*(a y y z)) = (((a y y z)*(R (b (a y y z) (1:X)) u w))*x) :=
  (Eq.symm (e12526 (((a y y z)*(R (b (a y y z) (1:X)) u w))*x) ((a y y z)*(x*(R (b x (b (a y y z) x)) u w))) ((x*(R (b x (b (a y y z) x)) u w))*(a y y z)) (Eq.symm (e7979 (a y y z) x u w)) (e18732 y z (x*(R (b x (b (a y y z) x)) u w)))))
theorem e20213 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(R (b x ((a y z z)*x)) u w))*(a z z y)) = (((a z z y)*(R (b (a z z y) (1:X)) u w))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(R (b x j) u w))*(a z z y))) (e18281 z y x))) (e20212 x z y u w))
theorem e20214 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x y)*(R (b (a x x y) (1:X)) z u))*w) = ((w*(R (T (a y x x) w) z u))*(a x x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((w*(R j z u))*(a x x y))) (Eq.symm (e13 (a y x x) w)))) (e20213 w y x z u)))
theorem e20215 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x y)*(R (b (a x x y) (1:X)) z u))*w) = ((w*(R (a y x x) z u))*(a x x y)) :=
  (Eq.trans (e20214 x y z u w) (congrArg (fun j : X => ((w*(R j z u))*(a x x y))) (e17797 y x w)))
theorem e20216 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x y)*(R (b (a x x y) (1:X)) z u))*w) = ((w*(a y x (L x z u)))*(a x x y)) :=
  (Eq.trans (e20215 x y z u w) (congrArg (fun j : X => ((w*j)*(a x x y))) (Eq.symm (e18714 y x z u))))
theorem e20217 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x y)*(R (b (a x x y) (1:X)) z u))*w) = ((w*(a x x y))*(a y x (L x z u))) :=
  (Eq.symm (e12439 ((w*(a x x y))*(a y x (L x z u))) ((w*(a y x (L x z u)))*(a x x y)) (((a x x y)*(R (b (a x x y) (1:X)) z u))*w) (Eq.symm (e20211 w y x z u)) (e20216 x y z u w)))
theorem e20218 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x y)*(R (a y x x) z u))*w) = ((w*(a x x y))*(a y x (L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((a x x y)*(R j z u))*w)) (e17489 x y))) (e20217 x y z u w))
theorem e20219 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x y)*(a y x (L x z u)))*w) = ((w*(a x x y))*(a y x (L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((a x x y)*j)*w)) (Eq.symm (e18714 y x z u)))) (e20218 x y z u w))
theorem e20220 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(a y y z))*(a z y (L y u w))) = ((a (a z y y) u w)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e18739 y z u w))) (e20219 y z u w x)))
theorem e20221 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (L y z u))*(w*(a y y x))) = ((a (a x y y) z u)*w) :=
  (e12526 ((a x y (L y z u))*(w*(a y y x))) ((w*(a y y x))*(a x y (L y z u))) ((a (a x y y) z u)*w) (e18766 x y z u (w*(a y y x))) (e20220 w y x z u))
theorem e20222 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (L (a x x y) z u) (1:X))*(w*(a x x y))) = ((a x x y)*((b (L (a x x y) z u) (1:X))*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L (a x x y) z u) (1:X))*(w*j))) (e17208 x y ((b (L (a x x y) z u) (1:X))*w)))) (e19017 (a x x y) z u w))
theorem e20223 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x x y)*((b (L (a x x y) z u) (1:X))*w)) = ((a (L y z u) x x)*(w*(a x x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(w*(a x x y)))) (e17853 x y z u))) (e20222 x y z u w)))
theorem e20224 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a (L x y z) u u)*(w*(a u u x))) = ((a u u x)*((a (L x y z) u u)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a u u x)*(j*w))) (e17853 u x y z))) (e20223 u x y z w)))
theorem e20225 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (L y z u))*(w*(a y y x))) = ((a y y x)*((a (L x z u) y y)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(w*(a y y x)))) (e18017 x z u y))) (e20224 x z u y w))
theorem e20226 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (L y z u))*(w*(a y y x))) = ((a y y x)*((a x y (L y z u))*w)) :=
  (Eq.trans (e20225 x y z u w) (congrArg (fun j : X => ((a y y x)*(j*w))) (e18017 x z u y)))
theorem e20227 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x x y) z) = u → (s z (a x x y)) = u :=
  fun h1 => (e13441 u (a x x y) z (Eq.trans (e17408 u x y) (Eq.symm h1)))
theorem e20228 [Identities X] [FlexibleAll X] (x y z : X) : (s x (a y y z)) = ((a z y y)*x) :=
  (e20227 y z x ((a z y y)*x) (e18281 y z x))
theorem e20229 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R (s (s x (a y y (L z u w))) (a z y y)) (a z y y) (a y y (L z u w))) = (s x (L ((a z y y)*(a y y (L z u w))) v5 (a y y z))) :=
  (Eq.trans (e87 x (a y y (L z u w)) (a z y y)) (congrArg (fun j : X => (s x j)) (Eq.symm (e20139 z y u w v5))))
theorem e20230 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R (s ((a (L x y z) u u)*w) (a x u u)) (a x u u) (a u u (L x y z))) = (s w (L ((a x u u)*(a u u (L x y z))) v5 (a u u x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s j (a x u u)) (a x u u) (a u u (L x y z)))) (e20228 w u (L x y z)))) (e20229 w u x y z v5))
theorem e20231 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R (s ((a x y (L y z u))*w) (a x y y)) (a x y y) (a y y (L x z u))) = (s w (L ((a x y y)*(a y y (L x z u))) v5 (a y y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (s (j*w) (a x y y)) (a x y y) (a y y (L x z u)))) (e18017 x z u y))) (e20230 x z u y w v5))
theorem e20232 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R ((a x x y)*((a y x (L x z u))*w)) (a y x x) (a x x (L y z u))) = (s w (L ((a y x x)*(a x x (L y z u))) v5 (a x x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (a y x x) (a x x (L y z u)))) (e20122 ((a y x (L x z u))*w) y x))) (e20231 y x z u w v5))
theorem e20233 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(y*z)) (z*y)) = u → (x*(K y z)) = u :=
  fun h1 => (e12594 (x*(K y z)) (z*y) u (Eq.trans (congrArg (fun j : X => (s j (z*y))) (e14483 x y z)) h1))
theorem e20234 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(b (a y z (b (y*z) (1:X))) (1:X)))*(L (a y z (b (y*z) (1:X))) u w)) = ((x*(L (a y z (b (y*z) (1:X))) u w))*(y*(z*(b (y*z) (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(L (a y z (b (y*z) (1:X))) u w))*j)) (e18323 y z (1:X)))) (e20203 x (a y z (b (y*z) (1:X))) u w)))
theorem e20235 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(b (a y z (b (y*z) (1:X))) (1:X)))*(L (a y z (b (y*z) (1:X))) u w)) = ((x*(L (a z z y) u w))*(y*(z*(b (y*z) (1:X))))) :=
  (Eq.trans (e20234 x y z u w) (congrArg (fun j : X => ((x*(L j u w))*(y*(z*(b (y*z) (1:X)))))) (e19846 y z)))
theorem e20236 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(b (a y z (b (y*z) (1:X))) (1:X)))*(L (a y z (b (y*z) (1:X))) u w)) = ((x*(a z z (L y u w)))*(y*(z*(b (y*z) (1:X))))) :=
  (Eq.trans (e20235 x y z u w) (congrArg (fun j : X => ((x*j)*(y*(z*(b (y*z) (1:X)))))) (Eq.symm (e17590 z y u w))))
theorem e20237 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(b (a y z (b (y*z) (1:X))) (1:X)))*(L (a y z (b (y*z) (1:X))) u w)) = ((x*(a z z (L y u w)))*(a y z z)) :=
  (Eq.trans (e20236 x y z u w) (congrArg (fun j : X => ((x*(a z z (L y u w)))*j)) (e20126 y z)))
theorem e20238 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(a y y z))*(a u y y)) = (x*((a y y z)*(a u y y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(a y y z))*j)) (e17869 u y z x))) (e17720 x (a y y z) u y))
theorem e20239 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(b (a y z (b (y*z) (1:X))) (1:X)))*(L (a y z (b (y*z) (1:X))) u w)) = (x*((a z z (L y u w))*(a y z z))) :=
  (e12526 ((x*(b (a y z (b (y*z) (1:X))) (1:X)))*(L (a y z (b (y*z) (1:X))) u w)) ((x*(a z z (L y u w)))*(a y z z)) (x*((a z z (L y u w))*(a y z z))) (e20237 x y z u w) (e20238 x z (L y u w) y))
theorem e20240 [Identities X] [FlexibleAll X] (x y z u w : X) : (T (x*((a y y (L z u w))*(a z y y))) x) = ((b (a z y (b (z*y) (1:X))) (1:X))*((L (a z y (b (z*y) (1:X))) u w)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e20239 x z y u w))) (e18208 x (a z y (b (z*y) (1:X))) u w))
theorem e20241 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x y) = ((b (a z u (b (z*u) (1:X))) (1:X))*((L (a z u (b (z*u) (1:X))) w v5)*y)) → (y*((a u u (L z w v5))*(a z u u))) = x :=
  fun h1 => (e12483 (y*((a u u (L z w v5))*(a z u u))) y x (Eq.trans (e20240 y u z w v5) (Eq.symm h1)))
theorem e20242 [Identities X] [FlexibleAll X] (x y z u w : X) : (T ((x*(y*(z*(b (y*z) (1:X)))))*(L (a y z (b (y*z) (1:X))) u w)) x) = ((b (a y z (b (y*z) (1:X))) (1:X))*((L (a y z (b (y*z) (1:X))) u w)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((x*j)*(L (a y z (b (y*z) (1:X))) u w)) x)) (e18323 y z (1:X)))) (e18208 x (a y z (b (y*z) (1:X))) u w))
theorem e20243 [Identities X] [FlexibleAll X] (x y z u w : X) : (T ((x*(a y z z))*(L (a y z (b (y*z) (1:X))) u w)) x) = ((b (a y z (b (y*z) (1:X))) (1:X))*((L (a y z (b (y*z) (1:X))) u w)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((x*j)*(L (a y z (b (y*z) (1:X))) u w)) x)) (e20126 y z))) (e20242 x y z u w))
theorem e20244 [Identities X] [FlexibleAll X] (x y z u w : X) : (T ((x*(a y z z))*(L (a z z y) u w)) x) = ((b (a y z (b (y*z) (1:X))) (1:X))*((L (a y z (b (y*z) (1:X))) u w)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((x*(a y z z))*(L j u w)) x)) (e19846 y z))) (e20243 x y z u w))
theorem e20245 [Identities X] [FlexibleAll X] (x y z u w : X) : (T ((x*(a y z z))*(a z z (L y u w))) x) = ((b (a y z (b (y*z) (1:X))) (1:X))*((L (a y z (b (y*z) (1:X))) u w)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((x*(a y z z))*j) x)) (Eq.symm (e17590 z y u w)))) (e20244 x y z u w))
theorem e20246 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*(a y z z))*(a z z (L y u w))) = (x*((a z z (L y u w))*(a y z z))) :=
  (Eq.symm (e20241 ((x*(a y z z))*(a z z (L y u w))) x y z u w (e20245 x y z u w)))
theorem e20247 [Identities X] [FlexibleAll X] (x y z u w : X) : (s (x*((a y y (L z u w))*(a z y y))) ((a z y y)*(a y y (L z u w)))) = (R x (a z y y) (a y y (L z u w))) :=
  (Eq.symm (Eq.trans (e48 x (a z y y) (a y y (L z u w))) (congrArg (fun j : X => (s j ((a z y y)*(a y y (L z u w))))) (e20246 x z y u w))))
theorem e20248 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(K (a y y (L z u w)) (a z y y))) = (R x (a z y y) (a y y (L z u w))) :=
  (e20233 x (a y y (L z u w)) (a z y y) (R x (a z y y) (a y y (L z u w))) (e20247 x y z u w))
theorem e20249 [Identities X] [FlexibleAll X] (x y z u w : X) : (R x (a y z z) (a z z (L y u w))) = (x*(1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e17207 z (L y u w) (a y z z)))) (e20248 x z y u w)))
theorem e20250 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R x (a y z z) (a z z (L y u w))) = v5 → x = v5 :=
  fun h1 => (e111 x v5 (Eq.trans (Eq.symm (e20249 x y z u w)) h1))
theorem e20251 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (s x (L ((a y z z)*(a z z (L y u w))) v5 (a z z y))) = v6 → ((a z z y)*((a y z (L z u w))*x)) = v6 :=
  fun h1 => (e20250 ((a z z y)*((a y z (L z u w))*x)) y z u w v6 (Eq.trans (e20232 z y u w x v5) h1))
theorem e20252 [Identities X] [FlexibleAll X] (x y z : X) : ((a x x y)*(z*(a y x x))) = z :=
  (Eq.symm (e12594 z (a y x x) ((a x x y)*(z*(a y x x))) (e20122 (z*(a y x x)) y x)))
theorem e20253 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (y*(a z u u))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e20252 u z y))) (e19886 x u z (y*(a z u u)))))
theorem e20254 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z u))*(u*(a x y z))) = w → ((a x y z)*u) = w :=
  fun h1 => (e20005 (a x y z) u w (Eq.trans (congrArg (fun j : X => (j*(u*(a x y z)))) (Eq.symm (e12590 x y z u))) h1))
theorem e20255 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K x y)*(a z u w)) = ((a z u w)*(K x y)) :=
  (Eq.symm (e20254 z u w (K x y) ((K x y)*(a z u w)) (e13459 z u w x y ((K x y)*(a z u w)))))
theorem e20256 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((x*((a y z u)*(K w v5)))*(a x w (K (a y z u) v5))) = ((x*(K w v5))*(a y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(a x w (K (a y z u) v5)))) (e20255 w v5 y z u))) (e16829 x w v5 (a y z u)))
theorem e20257 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*((a y y z)*(K u w)))*(a x u (1:X))) = ((x*(K u w))*(a y y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*((a y y z)*(K u w)))*(a x u j))) (e17207 y z w))) (e20256 x y y z u w))
theorem e20258 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*((a y y z)*(K u w)))*(1:X)) = ((x*(K u w))*(a y y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*((a y y z)*(K u w)))*j)) (e269 x u))) (e20257 x y z u w))
theorem e20259 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((x*(K y z))*(a u u w)) = v5 → (x*((a u u w)*(K y z))) = v5 :=
  fun h1 => (e111 (x*((a u u w)*(K y z))) v5 (Eq.trans (e20258 x u w y z) h1))
theorem e20260 (x y z u : X) : (b x ((y*z)*u)) = (a y z u) → (y*(z*u)) = x :=
  fun h1 => (e12494 (y*(z*u)) ((y*z)*u) x (Eq.trans (Eq.symm (e267 y z u)) (Eq.symm h1)))
theorem e20261 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (a x x y) z (K u w)) = (1:X) :=
  (e12526 (a (a x x y) z (K u w)) (K (a x x y) (a w z u)) (1:X) (e13311 (a x x y) z u w) (e17207 x y (a w z u)))
theorem e20262 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (a x x y) z (K u w)) = (b v5 v5) :=
  (Eq.symm (e12439 (b v5 v5) (1:X) (a (a x x y) z (K u w)) (e243 v5) (e20261 x y z u w)))
theorem e20263 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a x x y)*z)*(K u w)) = ((a x x y)*(z*(K u w))) :=
  (Eq.symm (e20260 (((a x x y)*z)*(K u w)) (a x x y) z (K u w) (Eq.symm (e20262 x y z u w (((a x x y)*z)*(K u w))))))
theorem e20264 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*(a y y (b z (1:X)))) = (b ((a y y z)*x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (Eq.symm (e17393 y z)))) (e13109 x (a y y z)))
theorem e20265 [Identities X] [FlexibleAll X] (x y z : X) : (b ((a x x y)*z) (1:X)) = ((b z (1:X))*(a y x x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b z (1:X))*j)) (e17488 x y))) (e20264 z x y)))
theorem e20266 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (1:X) ((a x x y)*z))*(K u ((b z (1:X))*(a y x x)))) = (T (b (1:X) ((a x x y)*z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (1:X) ((a x x y)*z))*(K u j))) (e20265 x y z))) (e12945 (1:X) ((a x x y)*z) u))
theorem e20267 [Identities X] [FlexibleAll X] (x y z u : X) : (((a x x y)*z)*(K u ((b z (1:X))*(a y x x)))) = (T (b (1:X) ((a x x y)*z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u ((b z (1:X))*(a y x x))))) (e10 ((a x x y)*z)))) (e20266 x y z u))
theorem e20268 [Identities X] [FlexibleAll X] (x y z u : X) : (((a x x y)*z)*(K u (b z (a y x x)))) = (T (b (1:X) ((a x x y)*z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((a x x y)*z)*j)) (e14151 u z (a y x x)))) (e20267 x y z u))
theorem e20269 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(z*(K u (b z (a y x x))))) = (T (b (1:X) ((a x x y)*z)) u) :=
  (e12526 ((a x x y)*(z*(K u (b z (a y x x))))) (((a x x y)*z)*(K u (b z (a y x x)))) (T (b (1:X) ((a x x y)*z)) u) (Eq.symm (e20263 x y z u (b z (a y x x)))) (e20268 x y z u))
theorem e20270 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x x y)*(z*(K u (b z (a y x x))))) = (T ((a x x y)*z) u) :=
  (Eq.trans (e20269 x y z u) (congrArg (fun j : X => (T j u)) (e10 ((a x x y)*z))))
theorem e20271 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(K y (b x (a z u u))))*(a u u z)) = (T ((a u u z)*x) y) :=
  (e17409 u z (x*(K y (b x (a z u u)))) (T ((a u u z)*x) y) (e20270 u z x y))
theorem e20272 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((a y y z)*(K u (b x (a z y y))))) = (T ((a y y z)*x) u) :=
  (e20259 x u (b x (a z y y)) y z (T ((a y y z)*x) u) (e20271 x u z y))
theorem e20273 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((a y y z)*(K u (b x (a z y y))))) = (T (x*(a y y z)) u) :=
  (Eq.trans (e20272 x y z u) (congrArg (fun j : X => (T j u)) (e18732 y z x)))
theorem e20274 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y y)*((a z z u)*(K w ((a y y x)*(a u z z))))) = (T ((a x y y)*(a z z u)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y y)*((a z z u)*(K w j)))) (e18161 x y (a u z z)))) (e20273 (a x y y) z u w))
theorem e20275 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y y)*((a z z u)*(K w (a y y x)))) = (T ((a x y y)*(a z z u)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y y)*((a z z u)*j))) (e20253 w (a y y x) u z))) (e20274 x y z u w))
theorem e20276 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y y)*((a z z u)*(a w y (K x y)))) = (T ((a x y y)*(a z z u)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y y)*((a z z u)*j))) (Eq.symm (e13311 w y x y)))) (e20275 x y z u w))
theorem e20277 [Identities X] [FlexibleAll X] (x y z u w : X) : (T ((a x y y)*(a z z u)) w) = ((a x y y)*((a z z u)*(1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y y)*((a z z u)*j))) (e2737 w y x))) (e20276 x y z u w)))
theorem e20278 [Identities X] [FlexibleAll X] (x y z u w : X) : (T ((a x y y)*(a z z u)) w) = ((a x y y)*(a z z u)) :=
  (Eq.trans (e20277 x y z u w) (congrArg (fun j : X => ((a x y y)*j)) (e11 (a z z u))))
theorem e20279 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (s x (L (T ((a y z z)*(a z z (L y u w))) x) v5 (a z z y))) = (b ((a y z z)*(a z z (L y u w))) x) :=
  (Eq.trans (e13188 x ((a y z z)*(a z z (L y u w))) v5 (a z z y)) (congrArg (fun j : X => (b j x)) (e20139 y z u w v5)))
theorem e20280 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (s x (L ((a y z z)*(a z z (L y u w))) v5 (a z z y))) = (b ((a y z z)*(a z z (L y u w))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L j v5 (a z z y)))) (e20278 y z z (L y u w) x))) (e20279 x y z u w v5))
theorem e20281 [Identities X] [FlexibleAll X] (x y z u w : X) : (b ((a x y y)*(a y y (L x z u))) w) = ((a y y x)*((a x y (L y z u))*w)) :=
  (Eq.symm (e20251 w x y z u (1:X) (b ((a x y y)*(a y y (L x z u))) w) (e20280 w x y z u (1:X))))
theorem e20282 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x x y)*((a y x (L x z u))*w)) = (b (a (a x x y) z u) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j w)) (e20134 y x z u))) (e20281 y x z u w)))
theorem e20283 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (L y z u))*(w*(a y y x))) = (b (a (a y y x) z u) w) :=
  (e12526 ((a x y (L y z u))*(w*(a y y x))) ((a y y x)*((a x y (L y z u))*w)) (b (a (a y y x) z u) w) (e20226 x y z u w) (e20282 y x z u w))
theorem e20284 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (a (a x x y) z u) w) = ((a (a y x x) z u)*w) :=
  (Eq.symm (e12526 ((a (a y x x) z u)*w) ((a y x (L x z u))*(w*(a x x y))) (b (a (a x x y) z u) w) (Eq.symm (e20221 y x z u w)) (e20283 y x z u w)))
theorem e20285 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (a (a x y y) z u) w) = ((a (a y y x) z u)*w) :=
  (Eq.symm (e12776 (a (a y y x) z u) (b (a (a x y y) z u) w) (a (a x y y) z u) w (e20284 y x z u (b (a (a x y y) z u) w))))
theorem e20286 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (a (a x y y) z u) (1:X)) (b (u*z) ((a y y x)*(u*(z*(a x y y))))) ((a y y x)*(u*(z*(a x y y))))) = (b ((a y y x)*(u*(z*(a x y y)))) (u*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j (1:X)) (b (u*z) ((a y y x)*(u*(z*(a x y y))))) ((a y y x)*(u*(z*(a x y y)))))) (e20200 u z y x))) (e12729 (u*z) ((a y y x)*(u*(z*(a x y y))))))
theorem e20287 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((a (a x x y) z u)*(1:X)) (b (u*z) ((a x x y)*(u*(z*(a y x x))))) ((a x x y)*(u*(z*(a y x x))))) = (b ((a x x y)*(u*(z*(a y x x)))) (u*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (u*z) ((a x x y)*(u*(z*(a y x x))))) ((a x x y)*(u*(z*(a y x x)))))) (e20285 y x z u (1:X)))) (e20286 y x z u))
theorem e20288 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a (a x x y) z u) (b (u*z) ((a x x y)*(u*(z*(a y x x))))) ((a x x y)*(u*(z*(a y x x))))) = (b ((a x x y)*(u*(z*(a y x x)))) (u*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (u*z) ((a x x y)*(u*(z*(a y x x))))) ((a x x y)*(u*(z*(a y x x)))))) (e11 (a (a x x y) z u)))) (e20287 x y z u))
theorem e20289 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a (a x x y) z u) (a (a y x x) z u) ((a x x y)*(u*(z*(a y x x))))) = (b ((a x x y)*(u*(z*(a y x x)))) (u*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a (a x x y) z u) j ((a x x y)*(u*(z*(a y x x)))))) (e20200 u z x y))) (e20288 x y z u))
theorem e20290 [Identities X] [FlexibleAll X] (x y z u : X) : (a (a x x (L y (a (a y x x) z u) ((a x x y)*(u*(z*(a y x x)))))) z u) = (b ((a x x y)*(u*(z*(a y x x)))) (u*z)) :=
  (e12526 (a (a x x (L y (a (a y x x) z u) ((a x x y)*(u*(z*(a y x x)))))) z u) (L (a (a x x y) z u) (a (a y x x) z u) ((a x x y)*(u*(z*(a y x x))))) (b ((a x x y)*(u*(z*(a y x x)))) (u*z)) (e20184 x y (a (a y x x) z u) ((a x x y)*(u*(z*(a y x x)))) z u) (e20289 x y z u))
theorem e20291 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((a x x y)*(z*(u*(a y x x)))) (z*u)) = (a (a x x y) u z) :=
  (Eq.symm (e12526 (a (a x x y) u z) (a (a x x (L y (a (a y x x) u z) ((a x x y)*(z*(u*(a y x x)))))) u z) (b ((a x x y)*(z*(u*(a y x x)))) (z*u)) (Eq.symm (e20195 x y u z ((a x x y)*(z*(u*(a y x x)))))) (e20290 x y u z)))
theorem e20292 [Identities X] [FlexibleAll X] (x y z u : X) : (a (a x x y) z u) = (a u z (a y x x)) :=
  (Eq.symm (e20123 x y u z (a (a x x y) z u) (e20291 x y u z)))
theorem e20293 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (a y z z) x u)) = (a (a z z y) x x) :=
  (e12439 (a x x (L (a y z z) x u)) (a x x (a y z z)) (a (a z z y) x x) (e19148 x (a y z z) u) (e20292 z y x x))
theorem e20294 [Identities X] [FlexibleAll X] (x y z : X) : (a (a x x y) z z) = (a y x (a z z x)) :=
  (e12526 (a (a x x y) z z) (a z z (L (a y x x) z (1:X))) (a y x (a z z x)) (Eq.symm (e20293 z y x (1:X))) (e19130 z y x (1:X)))
theorem e20295 [Identities X] [FlexibleAll X] (x y z : X) : (a (a (x*y) z z) y x) = (a x y (a z z y)) :=
  (e12526 (a (a (x*y) z z) y x) (a (a y y x) z z) (a x y (a z z y)) (e20120 x y z) (e20294 y x z))
theorem e20296 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (b (y*z) (s (y*(z*u)) u))) = (a (a (b u (1:X)) (b z (1:X)) (b y (1:X))) x x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j x x)) (e17390 y z u))) (e17686 (b (y*z) (s (y*(z*u)) u)) x)))
theorem e20297 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b (b x (1:X)) y)) (1:X)) = (b x (b (s y x) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e16989 y x))) (e13113 (s y x) x))
theorem e20298 [Identities X] [FlexibleAll X] (x y : X) : (b x (b (s y x) (1:X))) = (b (L y x x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e19221 x y))) (e20297 x y)))
theorem e20299 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (b (s y z) (1:X))) = (a (b z y) x (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j x (b x (1:X)))) (e43 y z))) (e17069 (s y z) z x)))
theorem e20300 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (b (s y z) (1:X))) (a (b z y) x (b x (1:X)))) = ((b (b (s y z) (1:X)) (1:X))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (b (s y z) (1:X))) j)) (e20299 x y z))) (e18617 x (b (s y z) (1:X))))
theorem e20301 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b (s y x) (1:X))) (a y x (b x (1:X)))) = ((b (b (s y x) (1:X)) (1:X))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (b (s y x) (1:X))) j)) (e17564 x y))) (e20300 x y x))
theorem e20302 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b (s y x) (1:X))) (a y x (b x (1:X)))) = ((s y x)*x) :=
  (Eq.trans (e20301 x y) (congrArg (fun j : X => (j*x)) (e12437 (s y x))))
theorem e20303 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b (s y x) (1:X))) (a y x (b x (1:X)))) = y :=
  (Eq.symm (e12439 y ((s y x)*x) (b (b x (b (s y x) (1:X))) (a y x (b x (1:X)))) (Eq.symm (e17 y x)) (e20302 x y)))
theorem e20304 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b (s y x) (1:X))) (a x x y)) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (b (s y x) (1:X))) j)) (e17036 y x))) (e20303 x y))
theorem e20305 [Identities X] [FlexibleAll X] (x y : X) : (b (b (L x y y) (1:X)) (a y y x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (a y y x))) (e20298 y x))) (e20304 y x))
theorem e20306 [Identities X] [FlexibleAll X] (x y : X) : (b (L (b x (1:X)) y y) (a y y x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (a y y x))) (Eq.symm (e19279 x y)))) (e20305 x y))
theorem e20307 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L (b (b (x*y) (s (x*(y*z)) z)) (1:X)) u u) (a u u (b (x*y) (s (x*(y*z)) z))))*(z*(a (x*y) z (b z (L z y x))))) = (L z y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*(a (x*y) z (b z (L z y x)))))) (Eq.symm (e20306 (b (x*y) (s (x*(y*z)) z)) u)))) (e20010 x y z))
theorem e20308 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L (a (b x (1:X)) (b y (1:X)) (b z (1:X))) u u) (a u u (b (z*y) (s (z*(y*x)) x))))*(x*(a (z*y) x (b x (L x y z))))) = (L x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L j u u) (a u u (b (z*y) (s (z*(y*x)) x))))*(x*(a (z*y) x (b x (L x y z)))))) (e17390 z y x))) (e20307 z y x u))
theorem e20309 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L (a (b x (1:X)) (b y (1:X)) (b z (1:X))) u u) (a (a (b x (1:X)) (b y (1:X)) (b z (1:X))) u u))*(x*(a (z*y) x (b x (L x y z))))) = (L x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L (a (b x (1:X)) (b y (1:X)) (b z (1:X))) u u) j)*(x*(a (z*y) x (b x (L x y z)))))) (e20296 u z y x))) (e20308 x y z u))
theorem e20310 [Identities X] [FlexibleAll X] (x y z : X) : ((b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (1:X))*(x*(a (z*y) x (b x (L x y z))))) = (L x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*(a (z*y) x (b x (L x y z)))))) (e19231 (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (1:X)))) (e20309 x y z (1:X)))

end AimBound.Cert
