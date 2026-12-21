import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq031

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:1426. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e17901 [Identities X] (x y z u : X) : (b ((x*y)*(L y z u)) ((x*(y*(L y z u)))*y)) = (L y (L y z u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*(y*(L y z u)))*y))) (e172 x y z u))) (e17900 x y z u))
theorem e17902 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((x*y)*(L y z u)) ((x*y)*(y*(L y z u)))) = (L y (L y z u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*y)*(L y z u)) j)) (e17899 x y z u))) (e17901 x y z u))
theorem e17903 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (L x y z)) (L x y z) (u*x)) = (L x (L x y z) u) :=
  (e17883 (u*x) (L x y z) x (L x (L x y z) u) (e17902 u x y z))
theorem e17904 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (L x y z) (u*x)) = (L x (L x y z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (L x y z) (u*x))) (e3576 x y z))) (e17903 x y z u))
theorem e17905 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (L x (L y z u) (w*y)) y y) = (a (b y (1:X)) (L y (L y z u) w) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b y (1:X)) j x)) (e17904 y z u w))) (e17865 y (L y z u) (w*y) x)))
theorem e17906 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (b x (1:X)) (L x y z) u) = w → (a (L u y z) x x) = w :=
  fun h1 => (e17687 (L u y z) x w (Eq.trans (e17864 u y z x) h1))
theorem e17907 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a (L x (L y z u) (w*y)) y y) = v5 → (a (L x (L y z u) w) y y) = v5 :=
  fun h1 => (e17906 y (L y z u) w x v5 (Eq.trans (Eq.symm (e17905 x y z u w)) h1))
theorem e17908 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x (L y z u)) = w → (a (L (b y (1:X)) z u) x x) = w :=
  fun h1 => (e17589 x (b y (1:X)) z u w (Eq.trans (congrArg (fun j : X => (a x x (L j z u))) (e12437 y)) h1))
theorem e17909 [Identities X] [FlexibleAll X] (x y z : X) : (a (s x y) z y) = (a x z y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z y)) (e17 x y))) (e16971 (s x y) y z)))
theorem e17910 [Identities X] (x y z : X) : (T (s (x*y) x) z) = (s (x*(T y z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(T j z)) x)) (e53 x y))) (e946 x (s (x*y) x) z)))
theorem e17911 [Identities X] (x y z u : X) : (T (s (x*y) x) z) = (s u x) → (x*(T y z)) = u :=
  fun h1 => (e12801 (x*(T y z)) x u (Eq.trans (Eq.symm (e17910 x y z)) h1))
theorem e17912 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*y) (L x z u)) = (x*(s y (L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) j)) (e12871 x z u (s y (L x z u))))) (e1577 x y (L x z u)))
theorem e17913 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(s (T y x) (L x z u))) = (s (y*x) (L x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (L x z u))) (e23 x y))) (e17912 x (T y x) z u)))
theorem e17914 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(s (T y x) (L x z u))) = ((s y (L x z u))*x) :=
  (e12526 (x*(s (T y x) (L x z u))) (s (y*x) (L x z u)) ((s y (L x z u))*x) (e17913 x y z u) (e5365 y x z u))
theorem e17915 [Identities X] [FlexibleAll X] (x y z u : X) : (T (s x (L y z u)) y) = (s (T x y) (L y z u)) :=
  (e25 y (s (T x y) (L y z u)) (s x (L y z u)) (e17914 y x z u))
theorem e17916 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((L x y z)*u) x) = ((L x y z)*(T u x)) :=
  (Eq.symm (e17911 (L x y z) u x (T ((L x y z)*u) x) (e17915 ((L x y z)*u) x y z)))
theorem e17917 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T ((L x y z)*(b (L x y z) u)) x) u) = (K x (b (L x y z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (Eq.symm (e17916 x y z (b (L x y z) u))))) (e2725 (L x y z) u x))
theorem e17918 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (L x y z) u)) = (b (T u x) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j x) u)) (e3 (L x y z) u))) (e17917 x y z u)))
theorem e17919 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (L x y z) u)) = (K x u) :=
  (Eq.symm (e12439 (K x u) (b (T u x) u) (K x (b (L x y z) u)) (e2347 x u) (e17918 x y z u)))
theorem e17920 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x y (K (b (L y z u) w) v5)) = (L x v5 (K y w)) :=
  (Eq.trans (e15516 x y (b (L y z u) w) v5) (congrArg (fun j : X => (L x v5 j)) (e17919 y z u w)))
theorem e17921 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x y (K z (b u (L y w v5)))) = (L x z (K y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e12525 (L y w v5) u z))) (e17920 x y w v5 u z))
theorem e17922 [Identities X] (x y z u : X) : ((K x (K y z))*(z*u)) = ((T z (K x y))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*u))) (Eq.symm (e2590 x y z)))) (e2577 z (K x y) u))
theorem e17923 [Identities X] (x y z u w : X) : (((K x (K y z))*((z*u)*w))*(a (K x (K y z)) (z*u) w)) = (((T z (K x y))*u)*w) :=
  (Eq.trans (e4587 (K x (K y z)) (z*u) w) (congrArg (fun j : X => (j*w)) (e17922 x y z u)))
theorem e17924 [Identities X] (x y z u w : X) : (((K x (K y z))*((z*u)*w))*(1:X)) = (((T z (K x y))*u)*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x (K y z))*((z*u)*w))*j)) (e12421 x y z (z*u) w))) (e17923 x y z u w))
theorem e17925 [Identities X] (x y z u w : X) : ((K x (K y z))*((z*u)*w)) = (((T z (K x y))*u)*w) :=
  (e111 ((K x (K y z))*((z*u)*w)) (((T z (K x y))*u)*w) (e17924 x y z u w))
theorem e17926 [Identities X] (x y z u w v5 : X) : (b (((T x (K y z))*u)*w) ((K y (K z x))*((x*u)*(w*v5)))) = (L (L v5 w (x*u)) ((x*u)*w) (K y (K z x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((K y (K z x))*((x*u)*(w*v5))))) (e17925 y z x u w))) (e1800 (K y (K z x)) (x*u) w v5))
theorem e17927 [Identities X] (x y z u w v5 : X) : (L (L x y (z*u)) ((z*u)*y) (K w (K v5 z))) = (b (((T z (K w v5))*u)*y) (((T z (K w v5))*u)*(y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (((T z (K w v5))*u)*y) j)) (e17925 w v5 z u (y*x)))) (e17926 z w v5 u y x)))
theorem e17928 [Identities X] (x y z u w v5 : X) : (L (L x y (z*u)) ((z*u)*y) (K w (K v5 z))) = (L x y ((T z (K w v5))*u)) :=
  (Eq.symm (e12439 (L x y ((T z (K w v5))*u)) (b (((T z (K w v5))*u)*y) (((T z (K w v5))*u)*(y*x))) (L (L x y (z*u)) ((z*u)*y) (K w (K v5 z))) (e30 x y ((T z (K w v5))*u)) (e17927 x y z u w v5)))
theorem e17929 [Identities X] (x y z u w v5 : X) : (L x y ((T z (K u w))*v5)) = (L x y (z*v5)) :=
  (Eq.symm (e16046 (L x y (z*v5)) ((z*v5)*y) u w z (L x y ((T z (K u w))*v5)) (e17928 x y z v5 u w)))
theorem e17930 [Identities X] (x y z u w v5 : X) : (L x y (z*(b (T z (K u w)) v5))) = (L x y v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e3 (T z (K u w)) v5))) (e17929 x y z u w (b (T z (K u w)) v5))))
theorem e17931 [Identities X] (x y z u w v5 : X) : (L x y ((K (K z u) w)*v5)) = (L x y v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e2523 w (K z u) v5))) (e17930 x y w z u v5))
theorem e17932 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x y ((K z (K u w))*v5)) = (L x y v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y (j*v5))) (e12487 (K u w) z))) (e17931 x y u w (b z (1:X)) v5))
theorem e17933 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (K z (s u w))) = (L x y (K z (b w u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e3339 z w u))) (e17932 x y z w u (K z (b w u))))
theorem e17934 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K (b z u) u)) = (L x y (K (b z u) z)) :=
  (Eq.trans (e15855 x y z u) (congrArg (fun j : X => (L x y j)) (Eq.symm (e12584 z u))))
theorem e17935 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (a y z u)) = w → (L x y (K z u)) = w :=
  fun h1 => (e13163 x u y z w (Eq.trans (e15514 x u y z) h1))
theorem e17936 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (b y z) (K y u)) = w → (L x u (K z y)) = w :=
  fun h1 => (e17935 x u z y w (Eq.trans (Eq.symm (e16785 x y z u)) h1))
theorem e17937 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (K (b z u) z)) = w → (L x y (K u z)) = w :=
  fun h1 => (e17936 x z u y w (Eq.trans (e15516 x (b z u) z y) h1))
theorem e17938 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (K (b z u) u)) = w → (L x y (K u z)) = w :=
  fun h1 => (e17937 x y z u w (Eq.trans (Eq.symm (e17934 x y z u)) h1))
theorem e17939 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (K z (b u y))) = w → (L x z (K y u)) = w :=
  fun h1 => (e17938 x z u y w (Eq.trans (e15516 x z (b u y) y) h1))
theorem e17940 [Identities X] [FlexibleAll X] (x y z : X) : (T (b (b x y) z) (b y x)) = (s z (b x y)) :=
  (Eq.symm (e13441 (T (b (b x y) z) (b y x)) (b x y) z (e12840 (b (b x y) z) y x)))
theorem e17941 [Identities X] [FlexibleAll X] (x y : X) : (T (b x y) (b x (1:X))) = (s y (b (1:X) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b j y) (b x (1:X)))) (e10 x))) (e17940 (1:X) x y))
theorem e17942 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (a x y z) u) x (K z y)) = (s u (b (1:X) (a x y z))) :=
  (Eq.symm (e12526 (s u (b (1:X) (a x y z))) (T (b (a x y z) u) (b (a x y z) (1:X))) (L (b (a x y z) u) x (K z y)) (Eq.symm (e17941 (a x y z) u)) (e16666 (b (a x y z) u) x y z)))
theorem e17943 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b (a x y (b z u)) w) x (K y (b u z))) = (s w (b (1:X) (a x y (b z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (a x y (b z u)) w) x j)) (e12525 z u y))) (e17942 x y (b z u) w))
theorem e17944 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b (a x y (b (z*y) u)) w) x (K y (b u z))) = (s w (b (1:X) (a x y (b (z*y) u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (a x y (b (z*y) u)) w) x j)) (e16745 y u z))) (e17943 x y (z*y) u w))
theorem e17945 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (a x y (b (x*y) z)) u) y (K x z)) = (s u (b (1:X) (a x y (b (x*y) z)))) :=
  (e17939 (b (a x y (b (x*y) z)) u) x y z (s u (b (1:X) (a x y (b (x*y) z)))) (e17944 x y x z u))
theorem e17946 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (a x y (b (x*y) z)) u) y (K x z)) = (s u (a x y (b (x*y) z))) :=
  (Eq.trans (e17945 x y z u) (congrArg (fun j : X => (s u j)) (e10 (a x y (b (x*y) z)))))
theorem e17947 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b (a (s x (L y z u)) y (L y z u)) w) y (K (s x (L y z u)) (x*y))) = (s w (a (s x (L y z u)) y (b ((s x (L y z u))*y) (x*y)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (a (s x (L y z u)) y j) w) y (K (s x (L y z u)) (x*y)))) (e17887 x y z u))) (e17946 (s x (L y z u)) y (x*y) w))
theorem e17948 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x (a (s y (L z u w)) z (b ((s y (L z u w))*z) (y*z)))) = (L (b (a y z (L z u w)) x) z (K (s y (L z u w)) (y*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j x) z (K (s y (L z u w)) (y*z)))) (e17909 y (L z u w) z))) (e17947 y z u w x)))
theorem e17949 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x (a (s y (L z u w)) z (b ((s y (L z u w))*z) (y*z)))) = (L (b (a y z (L z u w)) x) z (K (y*z) (s (L z u w) y))) :=
  (Eq.trans (e17948 x y z u w) (congrArg (fun j : X => (L (b (a y z (L z u w)) x) z j)) (e12816 y (L z u w) (y*z))))
theorem e17950 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x (a (s y (L z u w)) z (b ((s y (L z u w))*z) (y*z)))) = (L (b (a y z (L z u w)) x) z (K (y*z) (b y (L z u w)))) :=
  (Eq.symm (e12439 (L (b (a y z (L z u w)) x) z (K (y*z) (b y (L z u w)))) (L (b (a y z (L z u w)) x) z (K (y*z) (s (L z u w) y))) (s x (a (s y (L z u w)) z (b ((s y (L z u w))*z) (y*z)))) (Eq.symm (e17933 (b (a y z (L z u w)) x) z (y*z) (L z u w) y)) (e17949 x y z u w)))
theorem e17951 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x (a (s y (L z u w)) z (b ((s y (L z u w))*z) (y*z)))) = (L (b (a y z (L z u w)) x) (y*z) (K z y)) :=
  (Eq.symm (e12439 (L (b (a y z (L z u w)) x) (y*z) (K z y)) (L (b (a y z (L z u w)) x) z (K (y*z) (b y (L z u w)))) (s x (a (s y (L z u w)) z (b ((s y (L z u w))*z) (y*z)))) (Eq.symm (e17921 (b (a y z (L z u w)) x) z (y*z) y u w)) (e17950 x y z u w)))
theorem e17952 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x (a (s y (L z u w)) z (b ((s y (L z u w))*z) (y*z)))) = (b (a y z (L z u w)) x) :=
  (Eq.symm (e12439 (b (a y z (L z u w)) x) (L (b (a y z (L z u w)) x) (y*z) (K z y)) (s x (a (s y (L z u w)) z (b ((s y (L z u w))*z) (y*z)))) (Eq.symm (e5141 (b (a y z (L z u w)) x) y z)) (e17951 x y z u w)))
theorem e17953 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x (a (s y (L z u w)) z (L z u w))) = (b (a y z (L z u w)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (a (s y (L z u w)) z j))) (e17887 y z u w))) (e17952 x y z u w))
theorem e17954 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x (a y z (L z u w))) = (b (a y z (L z u w)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e17909 y (L z u w) z))) (e17953 x y z u w))
theorem e17955 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (L x y z)) x (z*y)) = (b (z*y) (b (a z y x) (z*y))) :=
  (Eq.trans (e17380 x y z) (congrArg (fun j : X => (b (z*y) j)) (Eq.symm (e17363 z y x))))
theorem e17956 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L x y z) (L (L x y z) x u)) (L x y z) (u*x)) = (b (u*x) (s (u*x) (a u x (L x y z)))) :=
  (Eq.trans (e17955 (L x y z) x u) (congrArg (fun j : X => (b (u*x) j)) (Eq.symm (e17954 (u*x) u x y z))))
theorem e17957 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L (b (L x x y) x) z u) (1:X)) (L x z u) (y*x)) = (b (y*x) (s (y*x) (a y x (L x z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (L x z u) (y*x))) (e17400 x z u x y))) (e17956 x z u y))
theorem e17958 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L (a x y y) z u) (1:X)) (L y z u) (x*y)) = (b (x*y) (s (x*y) (a x y (L y z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (L j z u) (1:X)) (L y z u) (x*y))) (e17855 y x))) (e17957 y x z u))
theorem e17959 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (a (L x y z) u u) (1:X)) (L u y z) (x*u)) = (b (x*u) (s (x*u) (a x u (L u y z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j (1:X)) (L u y z) (x*u))) (Eq.symm (e17719 x y z u)))) (e17958 x u y z))
theorem e17960 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x x (L y z u)) (L x z u) (y*x)) = (b (y*x) (s (y*x) (a y x (L x z u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (L x z u) (y*x))) (e17490 (L y z u) x))) (e17959 y z u x))
theorem e17961 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (L y z u) (L x z u) (y*x))) = (b (y*x) (s (y*x) (a y x (L x z u)))) :=
  (e17481 x (L y z u) (L x z u) (y*x) (b (y*x) (s (y*x) (a y x (L x z u)))) (e17960 x y z u))
theorem e17962 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (L y z u) (L x z u) (y*x))) = (b (y*x) (b (a y x (L x z u)) (y*x))) :=
  (Eq.trans (e17961 x y z u) (congrArg (fun j : X => (b (y*x) j)) (e17954 (y*x) y x z u)))
theorem e17963 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (z*(K x y))) = (s (y*x) z) :=
  (e12495 (s (y*x) z) (x*y) (z*(K x y)) (e13822 y x z))
theorem e17964 [Identities X] [FlexibleAll X] (x y z : X) : (s ((x*y)*z) (((z*x)*y)*(K (x*y) z))) = (b ((z*x)*y) (z*(x*y))) :=
  (e12526 (s ((x*y)*z) (((z*x)*y)*(K (x*y) z))) (s (z*(x*y)) ((z*x)*y)) (b ((z*x)*y) (z*(x*y))) (e17963 (x*y) z ((z*x)*y)) (e17383 z x y))
theorem e17965 [Identities X] [FlexibleAll X] (x y z : X) : (s ((x*y)*z) ((R z x y)*(T (x*y) z))) = (b ((z*x)*y) (z*(x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*y)*z) j)) (e10889 z x y z))) (e17964 x y z))
theorem e17966 [Identities X] [FlexibleAll X] (x y z : X) : (s ((x*y)*z) (T ((R z x y)*(x*y)) z)) = (b ((z*x)*y) (z*(x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*y)*z) j)) (Eq.symm (e16912 z x y (x*y))))) (e17965 x y z))
theorem e17967 [Identities X] [FlexibleAll X] (x y z : X) : (s ((x*y)*z) (T ((z*x)*y) z)) = (b ((z*x)*y) (z*(x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*y)*z) (T j z))) (e72 z x y))) (e17966 x y z))
theorem e17968 [Identities X] [FlexibleAll X] (x y z : X) : (K ((x*y)*z) x) = (K (y*z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e72 x y z))) (e16910 x y z (y*z)))
theorem e17969 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*z) (K (y*z) x)) = ((x*y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((x*y)*z) j)) (e17968 x y z))) (e2566 ((x*y)*z) x))
theorem e17970 [Identities X] (x y z : X) : (((x*y)*z)*(K y x)) = ((x*y)*(z*(K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((x*y)*z)*j)) (e4406 y x z))) (e37 (x*y) z (K y x)))
theorem e17971 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*z) (K y x)) = (((y*x)*z)*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x y))) (e12831 y x z))) (e2687 y x ((x*y)*z))))
theorem e17972 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*z) (K y x)) = ((y*x)*(z*(K x y))) :=
  (Eq.symm (e12439 ((y*x)*(z*(K x y))) (((y*x)*z)*(K x y)) (T ((x*y)*z) (K y x)) (Eq.symm (e17970 y x z)) (e17971 x y z)))
theorem e17973 [Identities X] [FlexibleAll X] (x y z : X) : (s ((x*y)*z) ((y*z)*x)) = ((a x y z)*(K x (y*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (y*z)))) (Eq.symm (e12675 x y z)))) (e6913 ((x*y)*z) x (y*z))))
theorem e17974 [Identities X] [FlexibleAll X] (x y z : X) : (s x (T (y*x) z)) = (b (T (x*y) z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e13001 x y z))) (e12756 x (T (x*y) z)))
theorem e17975 [Identities X] [FlexibleAll X] (x y z : X) : (b (T (x*(s y x)) z) x) = (s x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (T j z))) (e17 y x))) (e17974 x (s y x) z)))
theorem e17976 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T (((x*y)*z)*((a z x y)*(K z (x*y)))) u) ((x*y)*z)) = (s ((x*y)*z) (T ((z*x)*y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (((x*y)*z)*j) u) ((x*y)*z))) (e17973 z x y))) (e17975 ((x*y)*z) ((z*x)*y) u))
theorem e17977 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T (T ((x*(y*z))*(a x y z)) (K (y*z) x)) u) ((y*z)*x)) = (s ((y*z)*x) (T ((x*y)*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j u) ((y*z)*x))) (Eq.symm (e17972 x (y*z) (a x y z))))) (e17976 y z x u))
theorem e17978 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T (T ((x*y)*z) (K (y*z) x)) u) ((y*z)*x)) = (s ((y*z)*x) (T ((x*y)*z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (T j (K (y*z) x)) u) ((y*z)*x))) (e4587 x y z))) (e17977 x y z u))
theorem e17979 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((x*y)*z) (T ((z*x)*y) u)) = (b (T ((z*x)*y) u) ((x*y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j u) ((x*y)*z))) (e17969 z x y))) (e17978 z x y u)))
theorem e17980 [Identities X] [FlexibleAll X] (x y z : X) : (b (T ((x*y)*z) x) ((y*z)*x)) = (b ((x*y)*z) (x*(y*z))) :=
  (Eq.symm (e12526 (b ((x*y)*z) (x*(y*z))) (s ((y*z)*x) (T ((x*y)*z) x)) (b (T ((x*y)*z) x) ((y*z)*x)) (Eq.symm (e17967 y z x)) (e17979 y z x x)))
theorem e17981 [Identities X] [FlexibleAll X] (x y z : X) : (b (T ((x*y)*z) x) ((y*z)*x)) = (b (x*y) (s (x*(y*z)) z)) :=
  (Eq.symm (e12439 (b (x*y) (s (x*(y*z)) z)) (b ((x*y)*z) (x*(y*z))) (b (T ((x*y)*z) x) ((y*z)*x)) (Eq.symm (e17381 x y z)) (e17980 x y z)))
theorem e17982 [Identities X] [FlexibleAll X] (x y : X) : (L (b x y) (b (b x y) (1:X)) (b x (1:X))) = (b (b y x) (1:X)) :=
  (Eq.trans (e17219 (b x y) x) (congrArg (fun j : X => (b j (1:X))) (e164 x y)))
theorem e17983 [Identities X] [FlexibleAll X] (x y : X) : (L (b x y) (b x y) x) = (b (b y x) (1:X)) :=
  (Eq.symm (e12526 (b (b y x) (1:X)) (L (b x y) (b (b x y) (1:X)) (b x (1:X))) (L (b x y) (b x y) x) (Eq.symm (e17982 x y)) (e17326 (b x y) x)))
theorem e17984 [Identities X] [FlexibleAll X] (x y z : X) : (L (a x y z) (b ((y*z)*x) (T ((x*y)*z) x)) ((y*z)*x)) = (b (b (T ((x*y)*z) x) ((y*z)*x)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b ((y*z)*x) (T ((x*y)*z) x)) ((y*z)*x))) (Eq.symm (e13275 x y z)))) (e17983 ((y*z)*x) (T ((x*y)*z) x)))
theorem e17985 [Identities X] [FlexibleAll X] (x y z : X) : (L (a x y z) (a x y z) ((y*z)*x)) = (b (b (T ((x*y)*z) x) ((y*z)*x)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a x y z) j ((y*z)*x))) (Eq.symm (e13275 x y z)))) (e17984 x y z))
theorem e17986 [Identities X] [FlexibleAll X] (x y z : X) : (L (a x y z) (a x y z) ((y*z)*x)) = (b (b (x*y) (s (x*(y*z)) z)) (1:X)) :=
  (Eq.trans (e17985 x y z) (congrArg (fun j : X => (b j (1:X))) (e17981 x y z)))
theorem e17987 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (L x y z)) x (y*z)) = (b (z*y) (s (z*(y*x)) x)) :=
  (Eq.symm (e16899 (b (z*y) (s (z*(y*x)) x)) (1:X) (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (L (b x (L x y z)) x (y*z)) (e17390 z y x) (e17527 x y z)))
theorem e17988 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (b x (L x y z)) x (y*z)) (1:X)) = u → (a (b x (1:X)) (b y (1:X)) (b z (1:X))) = u :=
  fun h1 => (e17532 x y z u (Eq.trans (Eq.symm (e17405 x y z (y*z))) h1))
theorem e17989 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b (x*y) (s (x*(y*z)) z)) (1:X)) = u → (a (b z (1:X)) (b y (1:X)) (b x (1:X))) = u :=
  fun h1 => (e17988 z y x u (Eq.trans (congrArg (fun j : X => (b j (1:X))) (e17987 z y x)) h1))
theorem e17990 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x y z) (a x y z) ((y*z)*x)) = u → (a (b z (1:X)) (b y (1:X)) (b x (1:X))) = u :=
  fun h1 => (e17989 x y z u (Eq.trans (Eq.symm (e17986 x y z)) h1))
theorem e17991 [Identities X] [FlexibleAll X] (x y z : X) : (L (b ((x*y)*z) (x*(y*z))) (b ((x*y)*z) (x*(y*z))) ((x*y)*z)) = (b (a x y z) (1:X)) :=
  (Eq.trans (e17983 ((x*y)*z) (x*(y*z))) (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e267 x y z))))
theorem e17992 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (x*y) (s (x*(y*z)) z)) (b ((x*y)*z) (x*(y*z))) ((x*y)*z)) = (b (a x y z) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b ((x*y)*z) (x*(y*z))) ((x*y)*z))) (e17381 x y z))) (e17991 x y z))
theorem e17993 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (x*y) (s (x*(y*z)) z)) (b (x*y) (s (x*(y*z)) z)) ((x*y)*z)) = (b (a x y z) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (x*y) (s (x*(y*z)) z)) j ((x*y)*z))) (e17381 x y z))) (e17992 x y z))
theorem e17994 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x y (L y z u)) (b (y*(L y z u)) (s (y*((L y z u)*x)) x)) ((y*(L y z u))*x)) = (b (a y (L y z u) x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (y*(L y z u)) (s (y*((L y z u)*x)) x)) ((y*(L y z u))*x))) (e17561 y z u x))) (e17993 y (L y z u) x))
theorem e17995 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x y (L y z u)) (a x y (L y z u)) ((y*(L y z u))*x)) = (b (a y (L y z u) x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a x y (L y z u)) j ((y*(L y z u))*x))) (e17561 y z u x))) (e17994 x y z u))
theorem e17996 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) (1:X)) (b x (1:X)) (b u (1:X))) = (b (a x (L x y z) u) (1:X)) :=
  (e17990 u x (L x y z) (b (a x (L x y z) u) (1:X)) (e17995 u x y z))
theorem e17997 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b x (L x y z)) x u) = w → (b (L (b (L x y z) x) x u) (1:X)) = w :=
  fun h1 => (e17403 x u y z w (Eq.trans (e17337 x u y z) h1))
theorem e17998 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (b (L x y z) x) x (z*y)) (1:X)) = (b (z*y) (b (a z y x) (z*y))) :=
  (e17997 x y z (z*y) (b (z*y) (b (a z y x) (z*y))) (e17955 x y z))
theorem e17999 [Identities X] [FlexibleAll X] (x y z : X) : (b (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (1:X)) = (b (z*y) (b (a z y x) (z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17406 x y z))) (e17998 x y z))
theorem e18000 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) (b (b (y*(L y z u)) (s (y*((L y z u)*x)) x)) (x*y))) = (b (a (b (L y z u) (1:X)) (b y (1:X)) (b x (1:X))) (1:X)) :=
  (Eq.symm (Eq.trans (e17999 (L y z u) y x) (congrArg (fun j : X => (b (x*y) (b j (x*y)))) (Eq.symm (e17561 y z u x)))))
theorem e18001 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) (b (b (y*(L y z u)) (s (y*((L y z u)*x)) x)) (x*y))) = (b (b (a y (L y z u) x) (1:X)) (1:X)) :=
  (Eq.trans (e18000 x y z u) (congrArg (fun j : X => (b j (1:X))) (e17996 y z u x)))
theorem e18002 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) (b (b (y*(L y z u)) (s (y*((L y z u)*x)) x)) (x*y))) = (a y (L y z u) x) :=
  (Eq.symm (e12439 (a y (L y z u) x) (b (b (a y (L y z u) x) (1:X)) (1:X)) (b (x*y) (b (b (y*(L y z u)) (s (y*((L y z u)*x)) x)) (x*y))) (Eq.symm (e12437 (a y (L y z u) x))) (e18001 x y z u)))
theorem e18003 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) (b (a x y (L y z u)) (x*y))) = (a y (L y z u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (b j (x*y)))) (e17561 y z u x))) (e18002 x y z u))
theorem e18004 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (L y z u) (L x z u) (y*x))) = (a x (L x z u) y) :=
  (e12526 (a x x (L (L y z u) (L x z u) (y*x))) (b (y*x) (b (a y x (L x z u)) (y*x))) (a x (L x z u) y) (e17962 x y z u) (e18003 y x z u))
theorem e18005 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L (b (L x y z) (1:X)) (L u y z) (x*u)) u u) = (a u (L u y z) x) :=
  (e17908 u (L x y z) (L u y z) (x*u) (a u (L u y z) x) (e18004 u x y z))
theorem e18006 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L (b (L x y z) (1:X)) (L u y z) x) u u) = (a u (L u y z) x) :=
  (e17907 (b (L x y z) (1:X)) u y z x (a u (L u y z) x) (e18005 x y z u))
theorem e18007 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) (1:X)) u u) = (a u (L u y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j u u)) (e17882 x y z (L u y z)))) (e18006 x y z u))
theorem e18008 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (L x y z) u) = (a x x (L u y z)) :=
  (Eq.symm (e12526 (a x x (L u y z)) (a (b (L u y z) (1:X)) x x) (a x (L x y z) u) (Eq.symm (e17686 (L u y z) x)) (e18007 u y z x)))
theorem e18009 [Identities X] [FlexibleAll X] (x y z : X) : (L (a x y z) (a x y z) ((y*z)*x)) = (a (b z (1:X)) (b y (1:X)) (b x (1:X))) :=
  (Eq.symm (e12439 (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (b (b (x*y) (s (x*(y*z)) z)) (1:X)) (L (a x y z) (a x y z) ((y*z)*x)) (Eq.symm (e17390 x y z)) (e17986 x y z)))
theorem e18010 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x x (L y z u)) (a x (L x z u) y) (((L x z u)*y)*x)) = (a (b y (1:X)) (b (L x z u) (1:X)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (a x (L x z u) y) (((L x z u)*y)*x))) (e18008 x z u y))) (e18009 x (L x z u) y))
theorem e18011 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x x (L y z u)) (a x x (L y z u)) (((L x z u)*y)*x)) = (a (b y (1:X)) (b (L x z u) (1:X)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a x x (L y z u)) j (((L x z u)*y)*x))) (e18008 x z u y))) (e18010 x y z u))
theorem e18012 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x x (L y z u)) (a x x (L y z u)) ((L x z u)*(y*x))) = (a (b y (1:X)) (b (L x z u) (1:X)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a x x (L y z u)) (a x x (L y z u)) j)) (e17878 x z u y))) (e18011 x y z u))
theorem e18013 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x x (L y z u)) (a x x (L y z u)) (x*(y*(L x z u)))) = (a (b y (1:X)) (b (L x z u) (1:X)) (b x (1:X))) :=
  (e12526 (L (a x x (L y z u)) (a x x (L y z u)) (x*(y*(L x z u)))) (L (a x x (L y z u)) (a x x (L y z u)) ((L x z u)*(y*x))) (a (b y (1:X)) (b (L x z u) (1:X)) (b x (1:X))) (Eq.symm (e17877 (a x x (L y z u)) x z u y)) (e18012 x y z u))
theorem e18014 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (L y z u) (a x x (L y z u)) (x*(y*(L x z u))))) = (a (b y (1:X)) (b (L x z u) (1:X)) (b x (1:X))) :=
  (e17481 x (L y z u) (a x x (L y z u)) (x*(y*(L x z u))) (a (b y (1:X)) (b (L x z u) (1:X)) (b x (1:X))) (e18013 x y z u))
theorem e18015 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (b (L y z u) (1:X)) (b y (1:X))) = (a y y (L x z u)) :=
  (Eq.symm (e17872 y (L x z u) (L x z u) (y*(x*(L y z u))) (a (b x (1:X)) (b (L y z u) (1:X)) (b y (1:X))) (e18014 y x z u)))
theorem e18016 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x y (L y z u)) (1:X)) = (a y y (L x z u)) :=
  (e12526 (b (a x y (L y z u)) (1:X)) (a (b x (1:X)) (b (L y z u) (1:X)) (b y (1:X))) (a y y (L x z u)) (Eq.symm (e17562 x y z u)) (e18015 x y z u))
theorem e18017 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L x y z) u u) = (a x u (L u y z)) :=
  (e16899 (a (L x y z) u u) (1:X) (a u u (L x y z)) (a x u (L u y z)) (e17490 (L x y z) u) (e18016 x u y z))
theorem e18018 [Identities X] (x y z u : X) : (b (T x y) ((K x y)*z)) = u → (b x z) = u :=
  fun h1 => (e12442 (T x y) (b x z) u (Eq.trans (congrArg (fun j : X => (b (T x y) j)) (e2768 x y z)) h1))
theorem e18019 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T x y) ((b y x)*z)) = u → (b x ((s x y)*z)) = u :=
  fun h1 => (e18018 x y ((s x y)*z) u (Eq.trans (congrArg (fun j : X => (b (T x y) j)) (e17722 x y z)) h1))
theorem e18020 [Identities X] [FlexibleAll X] (x y z : X) : (b ((s (x*y) x)*z) (x*y)) = (b (y*z) (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*y))) (e2619 x y z))) (e15818 x y (y*z)))
theorem e18021 [FlexibleAll X] (x y : X) : (b (b x y) (T y x)) = x :=
  (e117 (b x y) x (T y x) (Eq.symm (e12473 y x)))
theorem e18022 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (s x y)) (b y x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (s x y)) j)) (e12746 x y))) (e18021 x (s x y)))
theorem e18023 [Identities X] (x y z u : X) : (T (x*(L (b x (1:X)) y z)) (b x u)) = (b (b x u) (u*(L (b u (b x u)) y z))) :=
  (Eq.trans (e13 (x*(L (b x (1:X)) y z)) (b x u)) (congrArg (fun j : X => (b (b x u) j)) (e643 x y z u)))
theorem e18024 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x y) (y*(L (b y (b x y)) z u))) = (T (x*(L (b x (1:X)) z u)) y) :=
  (e12526 (b (b x y) (y*(L (b y (b x y)) z u))) (T (x*(L (b x (1:X)) z u)) (b x y)) (T (x*(L (b x (1:X)) z u)) y) (Eq.symm (e18023 x z u y)) (e17844 x z u y))
theorem e18025 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((b y x)*(L (b (b y x) (b (b x (s x y)) (b y x))) z u))) = (T ((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u)) (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b y x)*(L (b (b y x) (b (b x (s x y)) (b y x))) z u)))) (e18022 x y))) (e18024 (b x (s x y)) (b y x) z u))
theorem e18026 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u)) (b y x)) = (b x ((b y x)*(L (b (b y x) x) z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((b y x)*(L (b (b y x) j) z u)))) (e18022 x y))) (e18025 x y z u)))
theorem e18027 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u)) (b y x)) = (b x ((L y z u)*(b y x))) :=
  (Eq.trans (e18026 x y z u) (congrArg (fun j : X => (b x j)) (e277 y x z u)))
theorem e18028 [Identities X] [FlexibleAll X] (x y z u : X) : (((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u))*(b (b x (s x y)) (b y x))) = (x*(T ((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u)) (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T ((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u)) (b y x)))) (e18022 x y))) (e17845 (b x (s x y)) (b y x) z u)))
theorem e18029 [Identities X] [FlexibleAll X] (x y z u : X) : (((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u))*(b (b x (s x y)) (b y x))) = (x*(b x ((L y z u)*(b y x)))) :=
  (Eq.trans (e18028 x y z u) (congrArg (fun j : X => (x*j)) (e18027 x y z u)))
theorem e18030 [Identities X] [FlexibleAll X] (x y z u : X) : (((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u))*(b (b x (s x y)) (b y x))) = ((L y z u)*(b y x)) :=
  (Eq.symm (e12439 ((L y z u)*(b y x)) (x*(b x ((L y z u)*(b y x)))) (((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u))*(b (b x (s x y)) (b y x))) (Eq.symm (e3 x ((L y z u)*(b y x)))) (e18029 x y z u)))
theorem e18031 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x ((s x y)*(L (b (s x y) x) z u)))*(b (b x (s x y)) (b y x))) = ((L y z u)*(b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b x (s x y)) (b y x)))) (e220 x (s x y) z u))) (e18030 x y z u))
theorem e18032 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x ((s x y)*(L y z u)))*(b (b x (s x y)) (b y x))) = ((L y z u)*(b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x ((s x y)*(L j z u)))*(b (b x (s x y)) (b y x)))) (e97 x y))) (e18031 x y z u))
theorem e18033 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x ((s x y)*(L y z u)))*x) = ((L y z u)*(b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x ((s x y)*(L y z u)))*j)) (e18022 x y))) (e18032 x y z u))
theorem e18034 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((s x y)*(L y z u)) x) = ((L y z u)*(b y x)) :=
  (e13613 x ((s x y)*(L y z u)) ((L y z u)*(b y x)) (e18033 x y z u))
theorem e18035 [Identities X] [FlexibleAll X] (x y z u : X) : (s x ((L y z u)*(b y x))) = (b ((s x y)*(L y z u)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e18034 x y z u))) (e12756 x ((s x y)*(L y z u))))
theorem e18036 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((s (x*y) x)*(L x z u)) (x*y)) = (s (x*y) ((L x z u)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) ((L x z u)*j))) (e9 x y))) (e18035 (x*y) x z u)))
theorem e18037 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*y) ((L x z u)*y)) = (b (y*(L x z u)) (y*x)) :=
  (Eq.symm (e12526 (b (y*(L x z u)) (y*x)) (b ((s (x*y) x)*(L x z u)) (x*y)) (s (x*y) ((L x z u)*y)) (Eq.symm (e18020 x y (L x z u))) (e18036 x y z u)))
theorem e18038 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b (L x y z) u)*(L x y z)) ((b (L x y z) u)*x)) = (s (x*(b (L x y z) u)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(b (L x y z) u)) j)) (e3 (L x y z) u))) (e18037 x (b (L x y z) u) y z)))
theorem e18039 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T x (L y z u)) ((b (L y z u) x)*y)) = (s (y*(b (L y z u) x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b (L y z u) x)*y))) (Eq.symm (e12473 x (L y z u))))) (e18038 y z u x))
theorem e18040 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(b (L x y z) u)) u) = (b u ((s u (L x y z))*x)) :=
  (Eq.symm (e18019 u (L x y z) x (s (x*(b (L x y z) u)) u) (e18039 u x y z)))
theorem e18041 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((s x (L y z u))*y) x) = (y*(b (L y z u) x)) :=
  (e13025 (T ((s x (L y z u))*y) x) x (b x ((s x (L y z u))*y)) (y*(b (L y z u) x)) (e12875 ((s x (L y z u))*y) x) (e18040 y z u x))
theorem e18042 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (b x y) x (b y z)) z) = (T ((s z y)*x) z) :=
  (Eq.symm (Eq.trans (e12460 ((s z y)*x) z) (congrArg (fun j : X => (b j z)) (Eq.symm (e12546 x y z)))))
theorem e18043 [Identities X] [FlexibleAll X] (x y z : X) : (b (L (a x x y) x (b (L x x y) z)) z) = (T ((s z (L x x y))*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j x (b (L x x y) z)) z)) (e17218 x y))) (e18042 x (L x x y) z))
theorem e18044 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x x (L y x (b (L x x y) z))) z) = (T ((s z (L x x y))*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (Eq.symm (e17590 x y x (b (L x x y) z))))) (e18043 x y z))
theorem e18045 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x x (L y x (b (L x x y) z))) z) = (x*(b (L x x y) z)) :=
  (Eq.symm (e12439 (x*(b (L x x y) z)) (T ((s z (L x x y))*x) z) (b (a x x (L y x (b (L x x y) z))) z) (Eq.symm (e18041 z x x y)) (e18044 x y z)))
theorem e18046 [Identities X] [FlexibleAll X] (x y z : X) : (b (a (L x y (b (L y y (b x y)) z)) y y) z) = (y*(b (L y y (b x y)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e17768 y x y (b (L y y (b x y)) z)))) (e18045 y (b x y) z))
theorem e18047 [Identities X] [FlexibleAll X] (x y z : X) : (x*(b (L x x (b y x)) z)) = (b (a y x x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e17767 y x (b (L x x (b y x)) z)))) (e18046 y x z)))
theorem e18048 [Identities X] (x y z u w : X) : (s (x*y) (L y z u)) = w → ((s x (L y z u))*y) = w :=
  fun h1 => (Eq.symm (e13327 (x*y) ((s x (L y z u))*y) w (Eq.trans (congrArg (fun j : X => (s (x*y) j)) (e17887 x y z u)) h1)))
theorem e18049 [Identities X] (x y z : X) : (T x (L y y z)) = (x*(K x y)) :=
  (Eq.trans (e2349 x (L y y z)) (congrArg (fun j : X => (x*j)) (e14978 x y z)))
theorem e18050 [Identities X] (x y z : X) : (T x (L y y z)) = (T x y) :=
  (Eq.symm (e12439 (T x y) (x*(K x y)) (T x (L y y z)) (e2349 x y) (e18049 x y z)))
theorem e18051 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (b (x*y) z)) = (T (x*y) (b y (b x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*y) j)) (e212 y x z))) (e12630 x y (b y (b x z))))
theorem e18052 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (b y (b x z))) = (T (x*y) z) :=
  (Eq.symm (e12998 (x*y) z (T (x*y) (b y (b x z))) (e18051 x y z)))
theorem e18053 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (b y (a x x z))) = (T (x*y) (L x x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*y) (b y j))) (e17218 x z))) (e18052 x y (L x x z)))
theorem e18054 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (b y (a x x z))) = (T (x*y) x) :=
  (Eq.symm (e12439 (T (x*y) x) (T (x*y) (L x x z)) (T (x*y) (b y (a x x z))) (Eq.symm (e18050 (x*y) x z)) (e18053 x y z)))
theorem e18055 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (b y (a x x z))) = (y*x) :=
  (Eq.symm (e12439 (y*x) (T (x*y) x) (T (x*y) (b y (a x x z))) (Eq.symm (e12464 x y)) (e18054 x y z)))
theorem e18056 [Identities X] [FlexibleAll X] (x y z : X) : (s (a x x y) z) = (b z (a x x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (e17208 x y z))) (e12875 (a x x y) z))
theorem e18057 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(a y z z)) (1:X)) = ((a z z y)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (1:X))) (e17489 z y))) (e13110 x (a z z y)))
theorem e18058 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b y x)) = z → (a y x x) = z :=
  fun h1 => (e17588 x y z (Eq.trans (e17771 x y) h1))
theorem e18059 [Identities X] [FlexibleAll X] (x y z : X) : (a (s x y) x z) = (a (b y x) x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j x z)) (e12746 x y))) (e14869 (s x y) x z)))
theorem e18060 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b y x)) = z → (a y y x) = z :=
  fun h1 => (e17430 x y z (Eq.trans (e17033 x y) h1))
theorem e18061 [Identities X] [FlexibleAll X] (x y z u : X) : (a (s (T x y) z) (T x y) (b x (s x z))) = u → (a (T x y) (T x y) (s (T x y) z)) = u :=
  fun h1 => (e18060 (s (T x y) z) (T x y) u (Eq.trans (congrArg (fun j : X => (a (s (T x y) z) (T x y) j)) (e15664 x y z)) h1))
theorem e18062 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (T y z)) (T y z) (b y (s y x))) = u → (a (T y z) (T y z) (s (T y z) x)) = u :=
  fun h1 => (e18061 y z x u (Eq.trans (e18059 (T y z) x (b y (s y x))) h1))
theorem e18063 [Identities X] [FlexibleAll X] (x y z : X) : (a (s (T x y) z) (T x y) (b (T x y) (1:X))) = (a (s (T x y) z) (T x y) (b x (s x z))) :=
  (Eq.trans (e17033 (s (T x y) z) (T x y)) (congrArg (fun j : X => (a (s (T x y) z) (T x y) j)) (e15664 x y z)))
theorem e18064 [Identities X] [FlexibleAll X] (x y : X) : (b x (L x y (b y (1:X)))) = (a y y x) :=
  (e12526 (b x (L x y (b y (1:X)))) (a x y (b y (1:X))) (a y y x) (e16982 x y) (e17036 x y))
theorem e18065 [Identities X] [FlexibleAll X] (x y z : X) : (a x x y) = z → (a y x (b x (1:X))) = z :=
  fun h1 => (e17021 y x z (Eq.trans (e18064 y x) h1))
theorem e18066 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (b x y)) = z → (a y x (b x (1:X))) = z :=
  fun h1 => (e18065 x y z (Eq.trans (Eq.symm (e17770 x y)) h1))
theorem e18067 [Identities X] [FlexibleAll X] (x y : X) : (a x x (b x (b y x))) = (a x (b x (1:X)) y) :=
  (Eq.symm (e12439 (a x (b x (1:X)) y) (a x x (b y (1:X))) (a x x (b x (b y x))) (e17154 x y) (e17772 x y)))
theorem e18068 [Identities X] [FlexibleAll X] (x y : X) : (a (b x y) y (b y (1:X))) = (a y (b y (1:X)) x) :=
  (e18066 y (b x y) (a y (b y (1:X)) x) (e18067 y x))
theorem e18069 [Identities X] [FlexibleAll X] (x y z : X) : (((b (T x y) (K x y))*z)*(a (T x y) (b (T x y) (K x y)) z)) = (b x z) :=
  (Eq.symm (e12439 (b x z) (b (T x y) ((K x y)*z)) (((b (T x y) (K x y))*z)*(a (T x y) (b (T x y) (K x y)) z)) (Eq.symm (e8780 x y z)) (e13476 (T x y) (K x y) z)))
theorem e18070 [Identities X] [FlexibleAll X] (x y z : X) : (((b x (1:X))*y)*(a (T x z) (b (T x z) (K x z)) y)) = (b x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*y)*(a (T x z) (b (T x z) (K x z)) y))) (e11733 x z))) (e18069 x z y))
theorem e18071 [Identities X] [FlexibleAll X] (x y z : X) : (((b x (1:X))*y)*(a (T x z) (b x (1:X)) y)) = (b x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x (1:X))*y)*(a (T x z) j y))) (e11733 x z))) (e18070 x y z))
theorem e18072 [Identities X] [FlexibleAll X] (x y z : X) : (((b x (1:X))*y)*(b ((a (T x z) (b x (1:X)) y)*((b x (1:X))*y)) (1:X))) = ((b (b x y) (1:X))*((b x (1:X))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j (1:X))*((b x (1:X))*y))) (e18071 x y z))) (e17637 ((b x (1:X))*y) (a (T x z) (b x (1:X)) y))))
theorem e18073 [Identities X] [FlexibleAll X] (x y z : X) : (((b x (1:X))*y)*(b ((a (T x z) (b x (1:X)) y)*((b x (1:X))*y)) (1:X))) = (a y x (b x (1:X))) :=
  (Eq.symm (e12439 (a y x (b x (1:X))) ((b (b x y) (1:X))*((b x (1:X))*y)) (((b x (1:X))*y)*(b ((a (T x z) (b x (1:X)) y)*((b x (1:X))*y)) (1:X))) (Eq.symm (e17016 x y)) (e18072 x y z)))
theorem e18074 [Identities X] [FlexibleAll X] (x y : X) : (((b x (1:X))*y)*(b ((a x (b x (1:X)) y)*((b x (1:X))*y)) (1:X))) = (a y x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x (1:X))*y)*(b ((a j (b x (1:X)) y)*((b x (1:X))*y)) (1:X)))) (e14 x))) (e18073 x y x))
theorem e18075 [Identities X] [FlexibleAll X] (x y : X) : (((b x (1:X))*y)*(b (((b x (1:X))*y)*(a x (b x (1:X)) y)) (1:X))) = (a y x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x (1:X))*y)*(b j (1:X)))) (e17143 x (b x (1:X)) y))) (e18074 x y))
theorem e18076 [Identities X] [FlexibleAll X] (x y : X) : (((b x (1:X))*y)*(b (b x ((1:X)*y)) (1:X))) = (a y x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x (1:X))*y)*(b j (1:X)))) (e13476 x (1:X) y))) (e18075 x y))
theorem e18077 [Identities X] [FlexibleAll X] (x y : X) : (((b x (1:X))*y)*(b (b x y) (1:X))) = (a y x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x (1:X))*y)*(b (b x j) (1:X)))) (e8 y))) (e18076 x y))
theorem e18078 [Identities X] [FlexibleAll X] (x y : X) : (((b x y)*(b y (1:X)))*(b (b y (s y x)) (1:X))) = (a (s y x) y (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b y (s y x)) (1:X)))) (e12799 y x))) (e18077 y (s y x)))
theorem e18079 [Identities X] [FlexibleAll X] (x y : X) : (((b x y)*(b y (1:X)))*(b (b y (s y x)) (1:X))) = (a (b x y) y (b y (1:X))) :=
  (Eq.symm (e12439 (a (b x y) y (b y (1:X))) (a (s y x) y (b y (1:X))) (((b x y)*(b y (1:X)))*(b (b y (s y x)) (1:X))) (Eq.symm (e18059 y x (b y (1:X)))) (e18078 x y)))
theorem e18080 [Identities X] [FlexibleAll X] (x y : X) : (((b x y)*(b y (1:X)))*(b (b y (s y x)) (1:X))) = (a y (b y (1:X)) x) :=
  (Eq.symm (e12439 (a y (b y (1:X)) x) (a (b x y) y (b y (1:X))) (((b x y)*(b y (1:X)))*(b (b y (s y x)) (1:X))) (Eq.symm (e18068 x y)) (e18079 x y)))
theorem e18081 [Identities X] [FlexibleAll X] (x y z : X) : ((T (b x (1:X)) y)*(s (T x y) z)) = ((b z (T x y))*(b (T x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (T x y) z))) (Eq.symm (e13229 x y)))) (e12799 (T x y) z))
theorem e18082 [Identities X] [FlexibleAll X] (x y z : X) : ((T (b x (1:X)) y)*(s (T x y) z)) = ((b z (T x y))*(T (b x (1:X)) y)) :=
  (Eq.trans (e18081 x y z) (congrArg (fun j : X => ((b z (T x y))*j)) (Eq.symm (e13229 x y))))
theorem e18083 [Identities X] [FlexibleAll X] (x y : X) : (L (L (b x (1:X)) x y) y (b y (1:X))) = ((b x y)*(b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y (1:X)))) (e12750 x y))) (e12698 (L (b x (1:X)) x y) y)))
theorem e18084 [Identities X] [FlexibleAll X] (x y z : X) : (L (L (b x (1:X)) x y) (T y z) (b (T y z) (1:X))) = ((b x (T y z))*(b (T y z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (T y z) (1:X)))) (e12934 x y z))) (e12698 (L (b x (1:X)) x y) (T y z))))
theorem e18085 [Identities X] [FlexibleAll X] (x y z : X) : (L (L (b x (1:X)) x y) (T y z) (b (T y z) (1:X))) = ((b x (T y z))*(T (b y (1:X)) z)) :=
  (Eq.trans (e18084 x y z) (congrArg (fun j : X => ((b x (T y z))*j)) (Eq.symm (e13229 y z))))
theorem e18086 [Identities X] [FlexibleAll X] (x y z : X) : (L (L (b x (1:X)) x y) (T y z) (T (b y (1:X)) z)) = ((b x (T y z))*(T (b y (1:X)) z)) :=
  (e12526 (L (L (b x (1:X)) x y) (T y z) (T (b y (1:X)) z)) (L (L (b x (1:X)) x y) (T y z) (b (T y z) (1:X))) ((b x (T y z))*(T (b y (1:X)) z)) (e17630 (L (b x (1:X)) x y) (T y z) y z) (e18085 x y z))
theorem e18087 [Identities X] [FlexibleAll X] (x y z : X) : (L (L (b x (1:X)) x y) y (b y (1:X))) = ((b x (T y z))*(T (b y (1:X)) z)) :=
  (Eq.symm (e12526 ((b x (T y z))*(T (b y (1:X)) z)) (L (L (b x (1:X)) x y) (T y z) (T (b y (1:X)) z)) (L (L (b x (1:X)) x y) y (b y (1:X))) (Eq.symm (e18086 x y z)) (e17646 (L (b x (1:X)) x y) y z)))
theorem e18088 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (T y z))*(T (b y (1:X)) z)) = ((b x y)*(b y (1:X))) :=
  (Eq.symm (e12526 ((b x y)*(b y (1:X))) (L (L (b x (1:X)) x y) y (b y (1:X))) ((b x (T y z))*(T (b y (1:X)) z)) (Eq.symm (e18083 x y)) (e18087 x y z)))
theorem e18089 [Identities X] [FlexibleAll X] (x y z : X) : ((T (b x (1:X)) y)*(s (T x y) z)) = ((b z x)*(b x (1:X))) :=
  (e12526 ((T (b x (1:X)) y)*(s (T x y) z)) ((b z (T x y))*(T (b x (1:X)) y)) ((b z x)*(b x (1:X))) (e18082 x y z) (e18088 z x y))
theorem e18090 [Identities X] [FlexibleAll X] (x y z : X) : (a (s (T x y) z) (T x y) (b (T x y) (1:X))) = (((b (T x y) (1:X))*(s (T x y) z))*(b (b x (s x z)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((b (T x y) (1:X))*(s (T x y) z))*(b j (1:X)))) (e15664 x y z))) (e18077 (T x y) (s (T x y) z))))
theorem e18091 [Identities X] [FlexibleAll X] (x y z : X) : (a (s (T x y) z) (T x y) (b (T x y) (1:X))) = (((T (b x (1:X)) y)*(s (T x y) z))*(b (b x (s x z)) (1:X))) :=
  (Eq.trans (e18090 x y z) (congrArg (fun j : X => ((j*(s (T x y) z))*(b (b x (s x z)) (1:X)))) (Eq.symm (e13229 x y))))
theorem e18092 [Identities X] [FlexibleAll X] (x y z : X) : (a (s (T x y) z) (T x y) (b (T x y) (1:X))) = (((b z x)*(b x (1:X)))*(b (b x (s x z)) (1:X))) :=
  (Eq.trans (e18091 x y z) (congrArg (fun j : X => (j*(b (b x (s x z)) (1:X)))) (e18089 x y z)))
theorem e18093 [Identities X] [FlexibleAll X] (x y z : X) : (a (s (T x y) z) (T x y) (b (T x y) (1:X))) = (a x (b x (1:X)) z) :=
  (Eq.symm (e12439 (a x (b x (1:X)) z) (((b z x)*(b x (1:X)))*(b (b x (s x z)) (1:X))) (a (s (T x y) z) (T x y) (b (T x y) (1:X))) (Eq.symm (e18080 z x)) (e18092 x y z)))
theorem e18094 [Identities X] [FlexibleAll X] (x y z : X) : (a (s (T x y) z) (T x y) (b x (s x z))) = (a x (b x (1:X)) z) :=
  (e12526 (a (s (T x y) z) (T x y) (b x (s x z))) (a (s (T x y) z) (T x y) (b (T x y) (1:X))) (a x (b x (1:X)) z) (Eq.symm (e18063 x y z)) (e18093 x y z))
theorem e18095 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (T y z)) (T y z) (b y (s y x))) = (a y (b y (1:X)) x) :=
  (e12526 (a (b x (T y z)) (T y z) (b y (s y x))) (a (s (T y z) x) (T y z) (b y (s y x))) (a y (b y (1:X)) x) (Eq.symm (e18059 (T y z) x (b y (s y x)))) (e18094 y z x))
theorem e18096 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (T y z)) (T y z) (b y (s y x))) = (a y y (b x (1:X))) :=
  (Eq.symm (e12439 (a y y (b x (1:X))) (a y (b y (1:X)) x) (a (b x (T y z)) (T y z) (b y (s y x))) (Eq.symm (e17154 y x)) (e18095 x y z)))
theorem e18097 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (T y z)) (T y z) (b y (s y x))) = (a x y y) :=
  (e12526 (a (b x (T y z)) (T y z) (b y (s y x))) (a y y (b x (1:X))) (a x y y) (e18096 x y z) (e17488 y x))
theorem e18098 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x y) (T x y) (s (T x y) z)) = (a z x x) :=
  (e18062 z x y (a z x x) (e18097 z x y))
theorem e18099 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x y) (T x y) (b z (T x y))) = (a z x x) :=
  (e17661 (T x y) (T x y) z (a z x x) (e18098 x y z))
theorem e18100 [Identities X] [FlexibleAll X] (x y z : X) : (a x (T y z) (T y z)) = (a x y y) :=
  (e18058 (T y z) x (a x y y) (e18099 y z x))
theorem e18101 [Identities X] [FlexibleAll X] (x y z : X) : (L (T x y) (T x y) z) = (L (T x y) x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x y) j z)) (e2800 x y))) (e12569 (T x y) (T x y) y z)))
theorem e18102 [Identities X] [FlexibleAll X] (x y z : X) : (L (L (T x y) (T x y) z) (a z (T x y) (T x y)) y) = (b (y*(a z (T x y) (T x y))) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (a z (T x y) (T x y)) y)) (e17854 z (T x y)))) (e513 (a z (T x y) (T x y)) x y))
theorem e18103 [Identities X] [FlexibleAll X] (x y z : X) : (L (L (T x y) x z) (a z (T x y) (T x y)) y) = (b (y*(a z (T x y) (T x y))) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (a z (T x y) (T x y)) y)) (e18101 x y z))) (e18102 x y z))
theorem e18104 [Identities X] [FlexibleAll X] (x y z : X) : (L (L (T x y) x z) (a z x x) y) = (b (y*(a z (T x y) (T x y))) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (L (T x y) x z) j y)) (e18100 z x y))) (e18103 x y z))
theorem e18105 [Identities X] [FlexibleAll X] (x y z : X) : (L (L (T x y) x z) (a z x x) y) = (b (y*(a z x x)) (x*y)) :=
  (Eq.trans (e18104 x y z) (congrArg (fun j : X => (b (y*j) (x*y))) (e18100 z x y)))
theorem e18106 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (L x y z) u)) = w → (T x u) = w :=
  fun h1 => (e12998 x u w (Eq.trans (Eq.symm (e17251 x y z u)) h1))
theorem e18107 [Identities X] [FlexibleAll X] (x y z : X) : (T x (b (L x x y) z)) = (T x ((a y x x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j z))) (e17854 y x))) (e17731 x (a y x x) z))
theorem e18108 [Identities X] [FlexibleAll X] (x y z : X) : (T x ((a y x x)*z)) = (T x z) :=
  (Eq.symm (e18106 x x y z (T x ((a y x x)*z)) (e18107 x y z)))
theorem e18109 [Identities X] [FlexibleAll X] (x y z : X) : ((b (a x y y) z)*(a x y y)) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (a x y y) z)*j)) (e17797 x y (b (a x y y) z)))) (e1157 (a x y y) z))
theorem e18110 [Identities X] [FlexibleAll X] (x y : X) : ((L x x y)*(a y x x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a y x x))) (e17854 y x))) (e18109 y x x))
theorem e18111 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*z) (b (y*z) ((x*y)*z))) = ((y*z)*(R x y z)) :=
  (Eq.trans (e12477 ((x*y)*z) (y*z)) (congrArg (fun j : X => ((y*z)*j)) (Eq.symm (e48 x y z))))
theorem e18112 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*z) (R (T x (y*z)) y z)) = ((y*z)*(R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((x*y)*z) j)) (e2020 y z x))) (e18111 x y z))
theorem e18113 [Identities X] [FlexibleAll X] (x y z : X) : (T ((x*y)*z) (L (T x (y*z)) y z)) = ((y*z)*(R x y z)) :=
  (Eq.symm (e12526 ((y*z)*(R x y z)) (T ((x*y)*z) (R (T x (y*z)) y z)) (T ((x*y)*z) (L (T x (y*z)) y z)) (Eq.symm (e18112 x y z)) (e10247 ((x*y)*z) (T x (y*z)) y z)))
theorem e18114 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (L (T (L x x z) ((a z x x)*y)) (a z x x) y)) = (((a z x x)*y)*(R (L x x z) (a z x x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*y) (L (T (L x x z) ((a z x x)*y)) (a z x x) y))) (e18110 x z))) (e18113 (L x x z) (a z x x) y))
theorem e18115 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (L (L (T x ((a z x x)*y)) x z) (a z x x) y)) = (((a z x x)*y)*(R (L x x z) (a z x x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*y) (L j (a z x x) y))) (Eq.symm (e41 x ((a z x x)*y) x z)))) (e18114 x y z))
theorem e18116 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (L (L (T x y) x z) (a z x x) y)) = (((a z x x)*y)*(R (L x x z) (a z x x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*y) (L (L j x z) (a z x x) y))) (e18108 x z y))) (e18115 x y z))
theorem e18117 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (b (y*(a z x x)) (x*y))) = (((a z x x)*y)*(R (L x x z) (a z x x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*y) j)) (e18105 x y z))) (e18116 x y z))
theorem e18118 [Identities X] [FlexibleAll X] (x y z : X) : (((a x y y)*z)*(R (L y y x) (a x y y) z)) = (T (y*z) (b (z*(a x y y)) (1:X))) :=
  (Eq.symm (e16664 (y*z) (z*(a x y y)) (((a x y y)*z)*(R (L y y x) (a x y y) z)) (e18117 y z x)))
theorem e18119 [Identities X] [FlexibleAll X] (x y z : X) : (((a x y y)*z)*(R (L y y x) (a x y y) z)) = (T (y*z) ((a y y x)*(b z (1:X)))) :=
  (Eq.trans (e18118 x y z) (congrArg (fun j : X => (T (y*z) j)) (e18057 z x y)))
theorem e18120 [Identities X] [FlexibleAll X] (x y z : X) : (((a x y y)*z)*(R (L y y x) (a x y y) z)) = (T (y*z) (s (a y y x) z)) :=
  (Eq.symm (e12439 (T (y*z) (s (a y y x) z)) (T (y*z) ((a y y x)*(b z (1:X)))) (((a x y y)*z)*(R (L y y x) (a x y y) z)) (Eq.symm (e13924 (y*z) (a y y x) z)) (e18119 x y z)))
theorem e18121 [Identities X] [FlexibleAll X] (x y z : X) : (((a x y y)*z)*(R (L y y x) (a x y y) z)) = (T (y*z) (b z (a y y x))) :=
  (Eq.trans (e18120 x y z) (congrArg (fun j : X => (T (y*z) j)) (e18056 y x z)))
theorem e18122 [Identities X] [FlexibleAll X] (x y z : X) : (((a x y y)*z)*(R (L y y x) (a x y y) z)) = (z*y) :=
  (Eq.symm (e12439 (z*y) (T (y*z) (b z (a y y x))) (((a x y y)*z)*(R (L y y x) (a x y y) z)) (Eq.symm (e18055 y z x)) (e18121 x y z)))
theorem e18123 [Identities X] [FlexibleAll X] (x y z : X) : (((a x y y)*z)*(L (R y (a x y y) z) y x)) = (z*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((a x y y)*z)*j)) (e168 y y x (a x y y) z))) (e18122 x y z))
theorem e18124 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (L (R y (a z y y) x) y z)) = ((a z y y)*x) :=
  (e19 ((a z y y)*x) (L (R y (a z y y) x) y z) (x*y) (e18123 z y x))
theorem e18125 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (L y y z)) = ((a z y y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) (L j y z))) (e17811 y z x))) (e18124 x y z))
theorem e18126 [Identities X] [FlexibleAll X] (x y z : X) : ((s x (L y y z))*y) = ((a z y y)*x) :=
  (e18048 x y y z ((a z y y)*x) (e18125 x y z))
theorem e18127 [Identities X] (x y z u : X) : (x*(K (b y x) z)) = u → (y*(T (b y x) z)) = u :=
  fun h1 => (e12609 x (y*(T (b y x) z)) u (Eq.trans (congrArg (fun j : X => (x*j)) (e2503 x y z)) h1))
theorem e18128 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(K y (b x z))) = u → (z*(T (b z x) y)) = u :=
  fun h1 => (e18127 x z y u (Eq.trans (congrArg (fun j : X => (x*j)) (e12525 z x y)) h1))
theorem e18129 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L x y z)*(a u y (K x z))) = w → (x*(T (b x (L x y z)) u)) = w :=
  fun h1 => (e18128 (L x y z) u x w (Eq.trans (congrArg (fun j : X => ((L x y z)*j)) (e13312 u x y z)) h1))
theorem e18130 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (K z (L u w x))) = (a x y (K z u)) :=
  (e12526 (a x y (K z (L u w x))) (L (a x y (K z u)) w x) (a x y (K z u)) (e15565 x y z u w x) (e13154 x y (K z u) w))
theorem e18131 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L x y (K z u)) y (K u z)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y (K u z))) (Eq.symm (e13160 x y z u)))) (e13159 x u y z))
theorem e18132 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (K z u)) = w → (L w y (K u z)) = x :=
  fun h1 => (e12492 (L w y (K u z)) y (K z u) x (Eq.trans (e18131 w y u z) (Eq.symm h1)))
theorem e18133 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L x y (T z u)) y (K u z)) = (L x y z) :=
  (e18132 (L x y z) y z u (L x y (T z u)) (e16793 x y z u))
theorem e18134 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K (L z y (T x u)) u)) = (b (L z y (T x u)) (L z y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L z y (T x u)) j)) (e18133 z y x u))) (e13162 (L z y (T x u)) y u x)))
theorem e18135 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z (L u y (T x u)))) = (b (L z y (T x u)) (L z y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e7216 z y (T x u) u))) (e18134 x y z u))
theorem e18136 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y (T z u)) (L x y z)) = (a z y (K x (L u y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a z y (K x j))) (e15526 u y z))) (e18135 z y x u)))
theorem e18137 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L x y (T z u)) (L x y z)) = (a z y (K x u)) :=
  (Eq.symm (e12439 (a z y (K x u)) (a z y (K x (L u y z))) (b (L x y (T z u)) (L x y z)) (Eq.symm (e18130 z y x u y)) (e18136 x y z u)))
theorem e18138 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (b (b y x) x) z u)) = (b (L y z u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L j z u))) (e12460 y x))) (e13188 x y z u))
theorem e18139 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (b x y) y) z u) = (b (b (L x z u) y) y) :=
  (Eq.symm (e12519 y (L (b (b x y) y) z u) (b (L x z u) y) (e18138 y x z u)))
theorem e18140 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (b (L x y z) (L x u w)) (L x u w)) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e6689 x u w))) (e18139 x (L x u w) y z)))
theorem e18141 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x y (K z u)) (L z y x)) = (L z y (T x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L z y x))) (e18137 z y x u))) (e18140 z y (T x u) y x))
theorem e18142 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (a x y (K z u)) w) = (w*(a u y (K z x))) :=
  (e12526 (b (a x y (K z u)) w) ((a u y (K z x))*w) (w*(a u y (K z x))) (e14546 x y z u w) (e13394 u y z x w))
theorem e18143 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y z)*(a u y (K x z))) = (L x y (T z u)) :=
  (Eq.symm (e12526 (L x y (T z u)) (b (a z y (K x u)) (L x y z)) ((L x y z)*(a u y (K x z))) (Eq.symm (e18141 z y x u)) (e18142 z y x u (L x y z))))
theorem e18144 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(T (b x (L x y z)) u)) = (L x y (T z u)) :=
  (e18129 x y z u (L x y (T z u)) (e18143 x y z u))
theorem e18145 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b x (L x y z)) u) = (b x (L x y (T z u))) :=
  (Eq.symm (e117 x (T (b x (L x y z)) u) (L x y (T z u)) (e18144 x y z u)))
theorem e18146 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x (L x x y)) z) = (b x (L x x y)) :=
  (Eq.trans (e18145 x x y z) (congrArg (fun j : X => (b x j)) (e17874 x y z)))
theorem e18147 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (L x x y)) = z → (T (b x (L x x y)) u) = z :=
  fun h1 => (e12998 (b x (L x x y)) u z (Eq.trans (e18146 x y (b (b x (L x x y)) u)) h1))
theorem e18148 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x (L x x y)) z) = (a x x y) :=
  (e18147 x y (a x x y) z (e17218 x y))
theorem e18149 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x (L (T (b y (L y z u)) w) y (b (L y z (T u w)) x))) = ((s x (L y z (T u w)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L j y (b (L y z (T u w)) x)))) (Eq.symm (e18145 y z u w)))) (e12547 x y (L y z (T u w))))
theorem e18150 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (T (b y (L y y z)) u) y (b (L y y (T (z*y) u)) x))) = ((s x (L y y (T (z*y) u)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L (T (b y j) u) y (b (L y y (T (z*y) u)) x)))) (e17897 y z))) (e18149 x y y (z*y) u))
theorem e18151 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (a y y z) y (b (L y y (T (z*y) u)) x))) = ((s x (L y y (T (z*y) u)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L j y (b (L y y (T (z*y) u)) x)))) (e18148 y z u))) (e18150 x y z u))
theorem e18152 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (a y y z) y (b (L y y (z*y)) x))) = ((s x (L y y (T (z*y) u)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L (a y y z) y (b j x)))) (e17874 y (z*y) u))) (e18151 x y z u))
theorem e18153 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (a y y z) y (b (L y y z) x))) = ((s x (L y y (T (z*y) u)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (L (a y y z) y (b j x)))) (e17897 y z))) (e18152 x y z u))
theorem e18154 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (a y y (L z y (b (L y y z) x)))) = ((s x (L y y (T (z*y) u)))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e17590 y z y (b (L y y z) x))))) (e18153 x y z u))
theorem e18155 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x x (L y x (b (L x x y) z))) z) = ((s z (L x x (T (y*x) u)))*x) :=
  (e17209 z x (L y x (b (L x x y) z)) ((s z (L x x (T (y*x) u)))*x) (e18154 z x y u))
theorem e18156 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x x (L y x (b (L x x y) z))) z) = ((s z (L x x (y*x)))*x) :=
  (Eq.trans (e18155 x y z (y*x)) (congrArg (fun j : X => ((s z (L x x j))*x)) (e14 (y*x))))
theorem e18157 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x x (L y x (b (L x x y) z))) z) = ((s z (L x x y))*x) :=
  (Eq.trans (e18156 x y z) (congrArg (fun j : X => ((s z j)*x)) (e17897 x y)))
theorem e18158 [Identities X] [FlexibleAll X] (x y z : X) : ((s x (L y y z))*y) = (y*(b (L y y z) x)) :=
  (Eq.symm (e12526 (y*(b (L y y z) x)) (b (a y y (L z y (b (L y y z) x))) x) ((s x (L y y z))*y) (Eq.symm (e18045 y z x)) (e18157 y z x)))
theorem e18159 [Identities X] [FlexibleAll X] (x y z : X) : (x*(b (L x x y) z)) = ((a y x x)*z) :=
  (Eq.symm (e12526 ((a y x x)*z) ((s z (L x x y))*x) (x*(b (L x x y) z)) (Eq.symm (e18126 z x y)) (e18158 z x y)))
theorem e18160 [Identities X] [FlexibleAll X] (x y z : X) : ((a (b x y) y y)*z) = (b (a x y y) z) :=
  (Eq.symm (e12526 (b (a x y y) z) (y*(b (L y y (b x y)) z)) ((a (b x y) y y)*z) (Eq.symm (e18047 y x z)) (e18159 y (b x y) z)))
theorem e18161 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x y y) z) = ((a y y x)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e17579 x y))) (e18160 x y z)))
theorem e18162 [Identities X] [FlexibleAll X] (x y z : X) : ((a x x y)*((a y x x)*z)) = z :=
  (Eq.symm (e12442 (a y x x) z ((a x x y)*((a y x x)*z)) (e18161 y x ((a y x x)*z))))
theorem e18163 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x y y) z) = u → ((a y y x)*z) = u :=
  fun h1 => (e12527 (a y y x) (a x y y) z u (Eq.trans (e18162 y x (b (a x y y) z)) h1))
theorem e18164 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (a x y (L y z u)) w) = v5 → ((a y y (L x z u))*w) = v5 :=
  fun h1 => (e18163 (L x z u) y w v5 (Eq.trans (congrArg (fun j : X => (b j w)) (e18017 x z u y)) h1))
theorem e18165 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x y (a z u (L x w v5))) = x :=
  (e13093 x w v5 y (a z u (L x w v5)) x (e17128 (L x w v5) y z u))
theorem e18166 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (b y (1:X)) z u)) = (a y x (L x z u)) :=
  (e12526 (a x x (L (b y (1:X)) z u)) (a (L y z u) x x) (a y x (L x z u)) (e17717 x y z u) (e18017 y z u x))
theorem e18167 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (1:X))*((b (L x y z) (1:X))*u)) ((b (x*(L x y z)) (1:X))*u)) = (a (b x (1:X)) (b (L x y z) (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x (1:X))*((b (L x y z) (1:X))*u)) ((b j (1:X))*u))) (e17491 x y z))) (e17385 x (L x y z) u))
theorem e18168 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (1:X))*((R (b x (1:X)) (b y (1:X)) (b z (1:X)))*u)) = ((b (L x y z) (1:X))*((b x (1:X))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((b x (1:X))*u))) (e13120 x y z))) (e766 (b x (1:X)) (b y (1:X)) (b z (1:X)) u)))
theorem e18169 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L x y z) (1:X))*((b x (1:X))*u)) = ((b x (1:X))*((b (L x y z) (1:X))*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(j*u))) (e13120 x y z))) (e18168 x y z u)))
theorem e18170 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (1:X))*((b (L x y z) (1:X))*u)) ((b (x*(L x y z)) (1:X))*u)) = (a (b (L x y z) (1:X)) (b x (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b (x*(L x y z)) (1:X))*u))) (e18169 x y z u))) (e17385 (L x y z) x u))
theorem e18171 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) (1:X)) (b x (1:X)) u) = (a (b x (1:X)) (b (L x y z) (1:X)) u) :=
  (Eq.symm (e12526 (a (b x (1:X)) (b (L x y z) (1:X)) u) (b ((b x (1:X))*((b (L x y z) (1:X))*u)) ((b (x*(L x y z)) (1:X))*u)) (a (b (L x y z) (1:X)) (b x (1:X)) u) (Eq.symm (e18167 x y z u)) (e18170 x y z u)))
theorem e18172 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L (b x (1:X)) y z) u u) = (a u u (L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a u u (L j y z))) (e12437 x))) (e17717 u (b x (1:X)) y z)))
theorem e18173 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) y (L y z u)) = (a y y (L x z u)) :=
  (Eq.symm (e12526 (a y y (L x z u)) (a (L (b x (1:X)) z u) y y) (a (b x (1:X)) y (L y z u)) (Eq.symm (e18172 x z u y)) (e18017 (b x (1:X)) z u y)))
theorem e18174 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x x (L y z u)) (a (b y (1:X)) x (L x z u)) ((x*(L x z u))*(b y (1:X)))) = (a (b (L x z u) (1:X)) (b x (1:X)) (b (b y (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (a (b y (1:X)) x (L x z u)) ((x*(L x z u))*(b y (1:X))))) (e18173 y x z u))) (e18009 (b y (1:X)) x (L x z u)))
theorem e18175 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a x x (L y z u)) (a x x (L y z u)) ((x*(L x z u))*(b y (1:X)))) = (a (b (L x z u) (1:X)) (b x (1:X)) (b (b y (1:X)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a x x (L y z u)) j ((x*(L x z u))*(b y (1:X))))) (e18173 y x z u))) (e18174 x y z u))
theorem e18176 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (L (L y z u) (a x x (L y z u)) ((x*(L x z u))*(b y (1:X))))) = (a (b (L x z u) (1:X)) (b x (1:X)) (b (b y (1:X)) (1:X))) :=
  (e17481 x (L y z u) (a x x (L y z u)) ((x*(L x z u))*(b y (1:X))) (a (b (L x z u) (1:X)) (b x (1:X)) (b (b y (1:X)) (1:X))) (e18175 x y z u))
theorem e18177 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) (1:X)) (b x (1:X)) (b (b u (1:X)) (1:X))) = (a x x (L u y z)) :=
  (Eq.symm (e17872 x (L u y z) (L u y z) ((x*(L x y z))*(b u (1:X))) (a (b (L x y z) (1:X)) (b x (1:X)) (b (b u (1:X)) (1:X))) (e18176 x u y z)))
theorem e18178 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) (1:X)) (b x (1:X)) u) = (a x x (L u y z)) :=
  (e12526 (a (b (L x y z) (1:X)) (b x (1:X)) u) (a (b (L x y z) (1:X)) (b x (1:X)) (b (b u (1:X)) (1:X))) (a x x (L u y z)) (Eq.symm (e17685 (b (L x y z) (1:X)) (b x (1:X)) u)) (e18177 x y z u))
theorem e18179 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (b (L x y z) (1:X)) u) = (a x x (L u y z)) :=
  (e12526 (a (b x (1:X)) (b (L x y z) (1:X)) u) (a (b (L x y z) (1:X)) (b x (1:X)) u) (a x x (L u y z)) (Eq.symm (e18171 x y z u)) (e18178 x y z u))
theorem e18180 [Identities X] [FlexibleAll X] (x y z : X) : (s x (a (b x (1:X)) y z)) = (b (a (b x (1:X)) y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e8513 (b x (1:X)) y z))) (e15136 (a (b x (1:X)) y z) x)))
theorem e18181 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (a (b x (1:X)) y z) x) (1:X)) = (s x (a (b x (1:X)) y z)) :=
  (e12526 (b (s (a (b x (1:X)) y z) x) (1:X)) (b (b x (1:X)) (b (a (b x (1:X)) y z) (1:X))) (s x (a (b x (1:X)) y z)) (Eq.symm (e13112 x (a (b x (1:X)) y z))) (e17206 x y z))
theorem e18182 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (a (b x (1:X)) y z) x) (1:X)) = (b (a (b x (1:X)) y z) x) :=
  (Eq.symm (e12439 (b (a (b x (1:X)) y z) x) (s x (a (b x (1:X)) y z)) (b (s (a (b x (1:X)) y z) x) (1:X)) (Eq.symm (e18180 x y z)) (e18181 x y z)))
theorem e18183 [Identities X] [FlexibleAll X] (x y z : X) : (b ((a x y z)*x) (1:X)) = (b x (b (a x y z) (1:X))) :=
  (Eq.symm (e17199 x (a x y z) (b ((a x y z)*x) (1:X)) (e17202 x (b x (1:X)) y z (b ((a x y z)*x) (1:X)))))
theorem e18184 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (1:X)) (b (a (b x (1:X)) y z) (1:X))) = (x*(b (a (b x (1:X)) y z) (1:X))) :=
  (Eq.symm (e17110 (a (b x (1:X)) y z) x (b (b x (1:X)) (b (a (b x (1:X)) y z) (1:X))) (e18183 (b x (1:X)) y z)))
theorem e18185 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (a (b x (1:X)) y z) x) (1:X)) = (x*(b (a (b x (1:X)) y z) (1:X))) :=
  (e12526 (b (s (a (b x (1:X)) y z) x) (1:X)) (b (b x (1:X)) (b (a (b x (1:X)) y z) (1:X))) (x*(b (a (b x (1:X)) y z) (1:X))) (Eq.symm (e13112 x (a (b x (1:X)) y z))) (e18184 x y z))
theorem e18186 [Identities X] [FlexibleAll X] (x y z : X) : (x*(b (a (b x (1:X)) y z) (1:X))) = (b (a (b x (1:X)) y z) x) :=
  (Eq.symm (e12526 (b (a (b x (1:X)) y z) x) (b (s (a (b x (1:X)) y z) x) (1:X)) (x*(b (a (b x (1:X)) y z) (1:X))) (Eq.symm (e18182 x y z)) (e18185 x y z)))
theorem e18187 [Identities X] [FlexibleAll X] (x y z u : X) : (s (L (L x y (b y (1:X))) z u) y) = ((L x z u)*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e190 x z u y (b y (1:X))))) (e13364 (L x z u) y))
theorem e18188 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(s (L (L y x (b x (1:X))) z u) x)) = (L (x*(y*(b x (1:X)))) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) z u)) (e13364 y x))) (e4154 x (L y x (b x (1:X))) z u)))
theorem e18189 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*(y*(b x (1:X)))) z u) = (x*((L y z u)*(b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e18187 y x z u))) (e18188 x y z u)))
theorem e18190 [Identities X] [FlexibleAll X] (x y z : X) : ((x*y)*(b x (1:X))) = z → (x*(y*(b x (1:X)))) = z :=
  fun h1 => (e13194 x y (b x (1:X)) z (Eq.trans (congrArg (fun j : X => ((x*y)*j)) (e12708 x y)) h1))
theorem e18191 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (1:X)) y) = (z*y) → (L x (b x (1:X)) y) = z :=
  fun h1 => (e18 (L x (b x (1:X)) y) y z (Eq.trans (e12751 x y) h1))
theorem e18192 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (1:X)) (K y z)) = (x*(K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) j)) (e9068 y z x))) (e12778 x (K y z)))
theorem e18193 [Identities X] [FlexibleAll X] (x y z : X) : (L x (b x (1:X)) (K y z)) = x :=
  (e18191 x (K y z) x (e18192 x y z))
theorem e18194 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (a y z u) x)) = (L x y (K u z)) :=
  (e12439 (T x (b (a y z u) x)) (T x (a u z y)) (L x y (K u z)) (e12604 x y z u) (e15531 x y u z))
theorem e18195 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (T x (b y x)) z u)*y) = (y*(L x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(L j z u))) (e12475 x y))) (e17247 y x (b y x) z u)))
theorem e18196 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((L (L x y (K z u)) w v5)*(a y u z)) = ((a y u z)*(L x w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j w v5)*(a y u z))) (e18194 x y u z))) (e18195 x (a y u z) w v5))
theorem e18197 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L x y z)*(a (b x (1:X)) u w)) = ((a (b x (1:X)) u w)*(L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j y z)*(a (b x (1:X)) u w))) (e18193 x w u))) (e18196 x (b x (1:X)) w u y z))
theorem e18198 [Identities X] [FlexibleAll X] (x y z u w : X) : (((a (b x (1:X)) y z)*(L x u w))*(b (a (b x (1:X)) y z) (1:X))) = (L (L x u w) (a (b x (1:X)) y z) (b (a (b x (1:X)) y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (a (b x (1:X)) y z) (1:X)))) (e18197 x u w y z))) (e12698 (L x u w) (a (b x (1:X)) y z)))
theorem e18199 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a (b x (1:X)) y z)*((L x u w)*(b (a (b x (1:X)) y z) (1:X)))) = (L (L x u w) (a (b x (1:X)) y z) (b (a (b x (1:X)) y z) (1:X))) :=
  (e18190 (a (b x (1:X)) y z) (L x u w) (L (L x u w) (a (b x (1:X)) y z) (b (a (b x (1:X)) y z) (1:X))) (e18198 x y z u w))
theorem e18200 [Identities X] [FlexibleAll X] (x y z u w : X) : (L ((a (b x (1:X)) y z)*(x*(b (a (b x (1:X)) y z) (1:X)))) u w) = (L (L x u w) (a (b x (1:X)) y z) (b (a (b x (1:X)) y z) (1:X))) :=
  (e12526 (L ((a (b x (1:X)) y z)*(x*(b (a (b x (1:X)) y z) (1:X)))) u w) ((a (b x (1:X)) y z)*((L x u w)*(b (a (b x (1:X)) y z) (1:X)))) (L (L x u w) (a (b x (1:X)) y z) (b (a (b x (1:X)) y z) (1:X))) (e18189 (a (b x (1:X)) y z) x u w) (e18199 x y z u w))
theorem e18201 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (L x y z) (a (b x (1:X)) u w) (b (a (b x (1:X)) u w) (1:X))) = (L ((a (b x (1:X)) u w)*(b (a (b x (1:X)) u w) x)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((a (b x (1:X)) u w)*j) y z)) (e18186 x u w))) (e18200 x u w y z)))
theorem e18202 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (L x y z) (a (b x (1:X)) u w) (b (a (b x (1:X)) u w) (1:X))) = (L x y z) :=
  (Eq.trans (e18201 x y z u w) (congrArg (fun j : X => (L j y z)) (e3 (a (b x (1:X)) u w) x)))
theorem e18203 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b (a (b x (1:X)) y z) (1:X))*(L x u w)) = (b (a (b x (1:X)) y z) (L x u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a (b x (1:X)) y z) j)) (e18202 x u w y z))) (e12703 (a (b x (1:X)) y z) (L x u w))))
theorem e18204 [Identities X] (x y z u : X) : (T x (L y z (b z (1:X)))) = u → (T x y) = u :=
  fun h1 => (e12992 x y u (Eq.trans (Eq.symm (e13922 x y z)) h1))
theorem e18205 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((s (L x y (b y (1:X))) y)*(L y z u)) (L x y (b y (1:X)))) = ((L y z u)*((b y (1:X))*x)) :=
  (Eq.trans (e18034 (L x y (b y (1:X))) y z u) (congrArg (fun j : X => ((L y z u)*j)) (e12703 y x)))
theorem e18206 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((x*(b y (1:X)))*(L y z u)) (L x y (b y (1:X)))) = ((L y z u)*((b y (1:X))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*(L y z u)) (L x y (b y (1:X))))) (e13364 x y))) (e18205 x y z u))
theorem e18207 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((x*(b y (1:X)))*(L y z u)) x) = ((L y z u)*((b y (1:X))*x)) :=
  (e18204 ((x*(b y (1:X)))*(L y z u)) x y ((L y z u)*((b y (1:X))*x)) (e18206 x y z u))
theorem e18208 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((x*(b y (1:X)))*(L y z u)) x) = ((b y (1:X))*((L y z u)*x)) :=
  (Eq.symm (e12439 ((b y (1:X))*((L y z u)*x)) ((L y z u)*((b y (1:X))*x)) (T ((x*(b y (1:X)))*(L y z u)) x) (Eq.symm (e17820 y z u x)) (e18207 x y z u)))
theorem e18209 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((b x (1:X))*((L x y z)*u)) u) = (b u ((u*(b x (1:X)))*(L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j u)) (e18208 u x y z))) (e12875 ((u*(b x (1:X)))*(L x y z)) u))
theorem e18210 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((x*(b (s (1:X) y) (1:X)))*(L (s (1:X) y) z u))) = (s (y*((L (s (1:X) y) z u)*x)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*((L (s (1:X) y) z u)*x)) x)) (e97 (1:X) y))) (e18209 (s (1:X) y) z u x)))
theorem e18211 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((x*(b (s (1:X) y) (1:X)))*(L (s (1:X) y) z u))) = (s (y*((L (b y (1:X)) z u)*x)) x) :=
  (Eq.trans (e18210 x y z u) (congrArg (fun j : X => (s (y*((L j z u)*x)) x)) (e12528 y)))
theorem e18212 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*((L (b x (1:X)) y z)*u)) u) = (b u ((u*x)*(L (s (1:X) x) y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b u ((u*j)*(L (s (1:X) x) y z)))) (e97 (1:X) x))) (e18211 u x y z)))
theorem e18213 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*((L (b x (1:X)) y z)*u)) u) = (b u ((u*x)*(L (b x (1:X)) y z))) :=
  (Eq.trans (e18212 x y z u) (congrArg (fun j : X => (b u ((u*x)*(L j y z)))) (e12528 x)))
theorem e18214 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x y y) (b z z)) = u → (a y y x) = u :=
  fun h1 => (e17871 x y u (Eq.trans (congrArg (fun j : X => (b (a x y y) j)) (Eq.symm (e243 z))) h1))
theorem e18215 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) y) = z → (a y x x) = z :=
  fun h1 => (e17588 x y z (Eq.trans (Eq.symm (e17154 x y)) h1))
theorem e18216 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (L x (a y z z) u) z z) = w → (a x z z) = w :=
  fun h1 => (e18215 z x w (Eq.trans (Eq.symm (e17867 x y z u)) h1))
theorem e18217 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (a x y y) z u) = w → (a (L x z u) y y) = w :=
  fun h1 => (e17589 y x z u w (Eq.trans (e17718 y x z u) h1))
theorem e18218 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a (L x y z) u u) (a u (L (b u (1:X)) y z) x) (((L (b u (1:X)) y z)*x)*u)) = (a (b x (1:X)) (b (L (b u (1:X)) y z) (1:X)) (b u (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (a u (L (b u (1:X)) y z) x) (((L (b u (1:X)) y z)*x)*u))) (e17863 u y z x))) (e18009 u (L (b u (1:X)) y z) x))
theorem e18219 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a (L x y z) u u) (a (L x y z) u u) (((L (b u (1:X)) y z)*x)*u)) = (a (b x (1:X)) (b (L (b u (1:X)) y z) (1:X)) (b u (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a (L x y z) u u) j (((L (b u (1:X)) y z)*x)*u))) (e17863 u y z x))) (e18218 x y z u))
theorem e18220 [Identities X] [FlexibleAll X] (x y z u : X) : (L (a (L x y z) u u) (a (L x y z) u u) ((L (b u (1:X)) y z)*(x*u))) = (a (b x (1:X)) (b (L (b u (1:X)) y z) (1:X)) (b u (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a (L x y z) u u) (a (L x y z) u u) j)) (e17223 u y z x))) (e18219 x y z u))
theorem e18221 [Identities X] [FlexibleAll X] (x y z u : X) : (a (L (L x y z) (a (L x y z) u u) ((L (b u (1:X)) y z)*(x*u))) u u) = (a (b x (1:X)) (b (L (b u (1:X)) y z) (1:X)) (b u (1:X))) :=
  (e18217 (L x y z) u (a (L x y z) u u) ((L (b u (1:X)) y z)*(x*u)) (a (b x (1:X)) (b (L (b u (1:X)) y z) (1:X)) (b u (1:X))) (e18220 x y z u))
theorem e18222 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (1:X)) (b (L (b y (1:X)) z u) (1:X)) (b y (1:X))) = (a (L x z u) y y) :=
  (Eq.symm (e18216 (L x z u) (L x z u) y ((L (b y (1:X)) z u)*(x*y)) (a (b x (1:X)) (b (L (b y (1:X)) z u) (1:X)) (b y (1:X))) (e18221 x z u y)))
theorem e18223 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x y) z (b y x)) = (b x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x y) z j)) (e164 x y))) (e17224 (b x y) z (b x y) x))
theorem e18224 [Identities X] [FlexibleAll X] (x y : X) : (b (b (b x y) (1:X)) (b y x)) = ((b x y)*(b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y x))) (e18223 x y (b (b x y) (1:X))))) (e12751 (b x y) (b y x))))
theorem e18225 [Identities X] [FlexibleAll X] (x y z : X) : ((b ((x*y)*z) (x*(y*z)))*(b (x*(y*z)) ((x*y)*z))) = (b (b (b ((x*y)*z) (x*(y*z))) (1:X)) (a x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (b ((x*y)*z) (x*(y*z))) (1:X)) j)) (Eq.symm (e267 x y z)))) (e18224 ((x*y)*z) (x*(y*z)))))
theorem e18226 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (b ((x*y)*z) (x*(y*z))) (1:X)) (a x y z)) = ((b ((x*y)*z) (x*(y*z)))*(a x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b ((x*y)*z) (x*(y*z)))*j)) (Eq.symm (e267 x y z)))) (e18225 x y z)))
theorem e18227 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (b (x*y) (s (x*(y*z)) z)) (1:X)) (a x y z)) = ((b ((x*y)*z) (x*(y*z)))*(a x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j (1:X)) (a x y z))) (e17381 x y z))) (e18226 x y z))
theorem e18228 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (b (x*y) (s (x*(y*z)) z)) (1:X)) (a x y z)) = ((b (x*y) (s (x*(y*z)) z))*(a x y z)) :=
  (Eq.trans (e18227 x y z) (congrArg (fun j : X => (j*(a x y z))) (e17381 x y z)))
theorem e18229 [Identities X] [FlexibleAll X] (x y z : X) : ((b (x*y) (s (x*(y*z)) z))*(a x y z)) = (b (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (a x y z))) (e17390 x y z))) (e18228 x y z)))
theorem e18230 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (x*y) (s (x*(y*z)) z)) (b (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a x y z))) = (a x y z) :=
  (e117 (b (x*y) (s (x*(y*z)) z)) (a x y z) (b (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a x y z)) (e18229 x y z))
theorem e18231 [Identities X] [FlexibleAll X] (x y z : X) : (T (b (x*y) (s (x*(y*z)) z)) (b (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a x y z))) = (b (a x y z) (b (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a x y z))) :=
  (Eq.trans (e12460 (b (x*y) (s (x*(y*z)) z)) (b (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a x y z))) (congrArg (fun j : X => (b j (b (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a x y z)))) (e18230 x y z)))
theorem e18232 [Identities X] [FlexibleAll X] (x y z : X) : (b (((b x (1:X))*y)*z) (1:X)) = ((b z (1:X))*((b y (1:X))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*z) (1:X))) (e13108 y x))) (e13108 ((b y (1:X))*x) z))
theorem e18233 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x (1:X)) ((b y (1:X))*z)) = (b (b ((b z (1:X))*y) x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j x) (1:X))) (e13108 y z))) (e17041 ((b y (1:X))*z) x)))
theorem e18234 [Identities X] [FlexibleAll X] (x y z u w : X) : (s ((b x (1:X))*((b y (1:X))*z)) ((b u (1:X))*w)) = (b (b ((b w (1:X))*u) (((b z (1:X))*y)*x)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((b u (1:X))*w))) (e18232 z y x))) (e18233 (((b z (1:X))*y)*x) u w))
theorem e18235 [Identities X] [FlexibleAll X] (x y z : X) : (b (((b x (1:X))*(b y (1:X)))*z) ((b x (1:X))*((b y (1:X))*z))) = (s ((b x (1:X))*((b y (1:X))*z)) ((b (y*x) (1:X))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((b x (1:X))*((b y (1:X))*z)) (j*z))) (e13109 x y))) (e17383 (b x (1:X)) (b y (1:X)) z)))
theorem e18236 [Identities X] [FlexibleAll X] (x y z : X) : (b (((b x (1:X))*(b y (1:X)))*z) ((b x (1:X))*((b y (1:X))*z))) = (b (b ((b z (1:X))*(y*x)) (((b z (1:X))*y)*x)) (1:X)) :=
  (Eq.symm (e12439 (b (b ((b z (1:X))*(y*x)) (((b z (1:X))*y)*x)) (1:X)) (s ((b x (1:X))*((b y (1:X))*z)) ((b (y*x) (1:X))*z)) (b (((b x (1:X))*(b y (1:X)))*z) ((b x (1:X))*((b y (1:X))*z))) (Eq.symm (e18234 x y z (y*x) z)) (e18235 x y z)))
theorem e18237 [Identities X] [FlexibleAll X] (x y z : X) : (b (((b x (1:X))*(b y (1:X)))*z) ((b x (1:X))*((b y (1:X))*z))) = (b (a (b z (1:X)) y x) (1:X)) :=
  (Eq.trans (e18236 x y z) (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e267 (b z (1:X)) y x))))
theorem e18238 [Identities X] [FlexibleAll X] (x y z : X) : (b ((b (x*y) (1:X))*z) ((b y (1:X))*((b x (1:X))*z))) = (b (a (b z (1:X)) x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*z) ((b y (1:X))*((b x (1:X))*z)))) (e13109 y x))) (e18237 y x z))
theorem e18239 [Identities X] [FlexibleAll X] (x y : X) : (b (L x y (b y (1:X))) x) = (a x y y) :=
  (e12526 (b (L x y (b y (1:X))) x) (a y y (b x (1:X))) (a x y y) (e17580 x y) (e17488 y x))
theorem e18240 [FlexibleAll X] (x y z : X) : (T x y) = (z*y) → (b y x) = z :=
  fun h1 => (e18 (b y x) y z (Eq.trans (Eq.symm (e12473 x y)) h1))
theorem e18241 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a y y z)) = u → (b (a y y z) u) = x :=
  fun h1 => (e18240 u (a y y z) x (Eq.trans (e17408 u y z) (Eq.symm h1)))
theorem e18242 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(L y x z))*(a z x (L y x z))) = (x*y) :=
  (Eq.symm (e12425 z (x*y) ((z*x)*(L y x z)) ((x*(L y x z))*(a z x (L y x z))) (Eq.symm (e37 z x y)) (e13156 z x (L y x z))))
theorem e18243 [Identities X] [FlexibleAll X] (x y : X) : ((L x y y)*(a y y (L x y y))) = x :=
  (e12425 y ((L x y y)*(a y y (L x y y))) ((y*(L x y y))*(a y y (L x y y))) x (Eq.symm (e13155 y (L x y y) y (L x y y))) (Eq.symm (e18242 y x y)))
theorem e18244 [Identities X] [FlexibleAll X] (x y : X) : ((L x y y)*(a y y x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y y)*j)) (e17591 y x y))) (e18243 x y))
theorem e18245 [Identities X] [FlexibleAll X] (x y : X) : (b (a x x y) y) = (L y x x) :=
  (e18241 (L y x x) x y y (e18244 y x))
theorem e18246 [Identities X] [FlexibleAll X] (x y : X) : (x*(b y (s y x))) = (a x x (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e12728 x y))) (e17394 x y))
theorem e18247 [Identities X] [FlexibleAll X] (x y : X) : (T (b (x*y) x) (x*y)) = (b (y*x) x) :=
  (Eq.trans (e13740 (x*y) x) (congrArg (fun j : X => (b j x)) (e12464 x y)))
theorem e18248 [Identities X] [FlexibleAll X] (x y : X) : (T (b (x*y) x) (x*y)) = (b x (b y x)) :=
  (e12526 (T (b (x*y) x) (x*y)) (b (y*x) x) (b x (b y x)) (e18247 x y) (e12765 y x))
theorem e18249 [Identities X] [FlexibleAll X] (x y : X) : (T (b x (s x y)) (x*y)) = (b x (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*y))) (e12760 x y))) (e18248 x y))
theorem e18250 [Identities X] [FlexibleAll X] (x y : X) : (a x y (b x (s x y))) = (a x y (b x (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e18249 x y))) (e17834 x y (b x (s x y)))))
theorem e18251 (x y z : X) : (s x (a y z (b (y*z) x))) = (y*(z*(b (y*z) x))) :=
  (e12526 (s x (a y z (b (y*z) x))) (s ((y*z)*(b (y*z) x)) (a y z (b (y*z) x))) (y*(z*(b (y*z) x))) (Eq.symm (e12504 (y*z) x (a y z (b (y*z) x)))) (e4623 y z (b (y*z) x)))
theorem e18252 [Identities X] [FlexibleAll X] (x y : X) : (s x (a x y (b x (s x y)))) = (x*(y*(b (x*y) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (a x y j))) (e12760 x y))) (e18251 x x y))
theorem e18253 [Identities X] [FlexibleAll X] (x y : X) : (s x (a x y (b x (b y x)))) = (x*(y*(b (x*y) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e18250 x y))) (e18252 x y))
theorem e18254 [Identities X] [FlexibleAll X] (x y : X) : (b (a x y (b x (b y x))) x) = (x*(y*(b (x*y) x))) :=
  (e12526 (b (a x y (b x (b y x))) x) (s x (a x y (b x (b y x)))) (x*(y*(b (x*y) x))) (Eq.symm (e17155 x y (b x (b y x)))) (e18253 x y))
theorem e18255 [Identities X] [FlexibleAll X] (x y : X) : (b (a x y (b x (b y x))) x) = (x*(y*(b x (s x y)))) :=
  (Eq.trans (e18254 x y) (congrArg (fun j : X => (x*(y*j))) (e12760 x y)))
theorem e18256 [Identities X] [FlexibleAll X] (x y : X) : (b (a x y (b x (b y x))) (1:X)) = (y*(b x (s x y))) :=
  (Eq.symm (e12425 x (y*(b x (s x y))) (b (a x y (b x (b y x))) x) (b (a x y (b x (b y x))) (1:X)) (Eq.symm (e18255 x y)) (e17166 x y (b x (b y x)))))
theorem e18257 [Identities X] [FlexibleAll X] (x y z : X) : (b x (1:X)) = (y*(b z (s z y))) → (a z y (b z (b y z))) = x :=
  fun h1 => (e12494 (a z y (b z (b y z))) (1:X) x (Eq.trans (e18256 z y) (Eq.symm h1)))
theorem e18258 [Identities X] [FlexibleAll X] (x y : X) : (x*(b y (s y x))) = (b (a x x y) (1:X)) :=
  (Eq.symm (e12439 (b (a x x y) (1:X)) (a x x (b y (1:X))) (x*(b y (s y x))) (Eq.symm (e17393 x y)) (e18246 x y)))
theorem e18259 [Identities X] [FlexibleAll X] (x y : X) : (a x y (b x (b y x))) = (a y y x) :=
  (e18257 (a y y x) y x (Eq.symm (e18258 y x)))
theorem e18260 [Identities X] [FlexibleAll X] (x y : X) : (x*(y*(b x (s x y)))) = (b (a y y x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e18259 x y))) (e18255 x y)))
theorem e18261 [Identities X] [FlexibleAll X] (x y : X) : (x*(a y y (b x (1:X)))) = (b (a y y x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e18246 y x))) (e18260 x y))
theorem e18262 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a x z u)) = w → (x*(y*(a x z u))) = w :=
  fun h1 => (e13194 x y (a x z u) w (Eq.trans (congrArg (fun j : X => ((x*y)*j)) (e13154 x z u y)) h1))
theorem e18263 [Identities X] [FlexibleAll X] (x y : X) : ((x*y)*(a x (b x (1:X)) y)) = (b (b x (1:X)) y) :=
  (e12642 (x*y) (b (b x (1:X)) y) (a x (b x (1:X)) y) (e12792 x y))
theorem e18264 [Identities X] [FlexibleAll X] (x y : X) : ((x*y)*(a x x (b y (1:X)))) = (b (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e17154 x y))) (e18263 x y))
theorem e18265 [Identities X] [FlexibleAll X] (x y : X) : (x*(y*(a x x (b y (1:X))))) = (b (b x (1:X)) y) :=
  (e18262 x y x (b y (1:X)) (b (b x (1:X)) y) (e18264 x y))
theorem e18266 [Identities X] [FlexibleAll X] (x y : X) : (x*(b (a x x y) y)) = (b (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e18261 y x))) (e18265 x y))
theorem e18267 [Identities X] [FlexibleAll X] (x y : X) : (x*(L y x x)) = (b (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e18245 x y))) (e18266 x y))
theorem e18268 [Identities X] [FlexibleAll X] (x y : X) : (L (L x y (b y (1:X))) y y) = x :=
  (Eq.symm (e12425 y x (b (b y (1:X)) (L x y (b y (1:X)))) (L (L x y (b y (1:X))) y y) (Eq.symm (e12778 y x)) (e18267 y (L x y (b y (1:X))))))
theorem e18269 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y (b x (L x z u))) = x :=
  (e830 x y (b x (L x z u)) x (e17006 x y z u))
theorem e18270 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(T (b x (L x z u)) y)) = (x*((b x (L x z u))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((b x (L x z u))*y))) (e18269 x y z u))) (e14370 x y (b x (L x z u)))))
theorem e18271 [Identities X] [FlexibleAll X] (x y z u : X) : (((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z))*(b (b x (1:X)) (L u x (b x (1:X))))) = ((x*u)*(T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (L u x (b x (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) (L u x (b x (1:X)))))) (e12778 x u))) (e17845 (b x (1:X)) (L u x (b x (1:X))) y z)))
theorem e18272 [Identities X] [FlexibleAll X] (x y z u : X) : (((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z))*(b (b x (1:X)) (L u x (b x (1:X))))) = ((x*u)*(T (b x (L x y z)) (L u x (b x (1:X))))) :=
  (Eq.trans (e18271 x y z u) (congrArg (fun j : X => ((x*u)*(T j (L u x (b x (1:X)))))) (e291 x y z)))
theorem e18273 [Identities X] [FlexibleAll X] (x y z u : X) : (((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z))*(b (b x (1:X)) (L u x (b x (1:X))))) = ((x*u)*(T (b x (L x y z)) u)) :=
  (Eq.trans (e18272 x y z u) (congrArg (fun j : X => ((x*u)*j)) (e13923 (b x (L x y z)) u x)))
theorem e18274 [Identities X] [FlexibleAll X] (x y z u : X) : (((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z))*(b (b x (1:X)) (L u x (b x (1:X))))) = (x*((b x (L x y z))*u)) :=
  (Eq.symm (e12439 (x*((b x (L x y z))*u)) ((x*u)*(T (b x (L x y z)) u)) (((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z))*(b (b x (1:X)) (L u x (b x (1:X))))) (Eq.symm (e18270 x u y z)) (e18273 x y z u)))
theorem e18275 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (L x y z))*(b (b x (1:X)) (L u x (b x (1:X))))) = (x*((b x (L x y z))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b x (1:X)) (L u x (b x (1:X)))))) (e291 x y z))) (e18274 x y z u))
theorem e18276 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (L x y z))*(x*u)) = (x*((b x (L x y z))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L x y z))*j)) (e12778 x u))) (e18275 x y z u))
theorem e18277 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y (b y (1:X)))*((b (L x y (b y (1:X))) (L (L x y (b y (1:X))) y y))*z)) = ((b (L x y (b y (1:X))) x)*((L x y (b y (1:X)))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L x y (b y (1:X))) j)*((L x y (b y (1:X)))*z))) (e18268 x y))) (e18276 (L x y (b y (1:X))) y y z)))
theorem e18278 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y (b y (1:X)))*((b (L x y (b y (1:X))) (L (L x y (b y (1:X))) y y))*z)) = ((a x y y)*((L x y (b y (1:X)))*z)) :=
  (Eq.trans (e18277 x y z) (congrArg (fun j : X => (j*((L x y (b y (1:X)))*z))) (e18239 x y)))
theorem e18279 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y (b y (1:X)))*((b (L x y (b y (1:X))) x)*z)) = ((a x y y)*((L x y (b y (1:X)))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y (b y (1:X)))*((b (L x y (b y (1:X))) j)*z))) (e18268 x y))) (e18278 x y z))
theorem e18280 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y (b y (1:X)))*((a x y y)*z)) = ((a x y y)*((L x y (b y (1:X)))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y (b y (1:X)))*(j*z))) (e18239 x y))) (e18279 x y z))
theorem e18281 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x x y) z) = ((a y x x)*z) :=
  (Eq.symm (e12776 (a y x x) (b (a x x y) z) (a x x y) z (e18161 y x (b (a x x y) z))))
theorem e18282 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(a y (b y (1:X)) z)) (1:X)) = ((a z y (b y (1:X)))*(b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e17010 y z))) (e13109 (a y (b y (1:X)) z) x)))
theorem e18283 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (K z (b z u))) = w → (L x y (K z u)) = w :=
  fun h1 => (e17938 x y u z w (Eq.trans (congrArg (fun j : X => (L x y j)) (e12525 u z z)) h1))
theorem e18284 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (K (b y z) u)) = w → (L x u (K y z)) = w :=
  fun h1 => (e18283 x u y z w (Eq.trans (Eq.symm (e15516 x y (b y z) u)) h1))
theorem e18285 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (b y (b z u))) (b y (b z u)) (K y z)) = (T x (b (z*y) u)) :=
  (Eq.trans (e15524 x (b y (b z u)) y z) (congrArg (fun j : X => (T x j)) (e212 y z u)))
theorem e18286 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (b y (b z u))) z (K (b z u) y)) = (T x (b (z*y) u)) :=
  (e17936 (T x (b y (b z u))) y (b z u) z (T x (b (z*y) u)) (e18285 x y z u))
theorem e18287 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T x (b y (b z u))) y (K z u)) = (T x (b (z*y) u)) :=
  (e18284 (T x (b y (b z u))) z u y (T x (b (z*y) u)) (e18286 x y z u))
theorem e18288 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (T x (b (b y (1:X)) (b (a z u (b u (1:X))) w))) (b y (1:X)) (K (a z u (b u (1:X))) w)) = (T x (b (b (y*(a u (b u (1:X)) z)) (1:X)) w)) :=
  (Eq.trans (e18287 x (b y (1:X)) (a z u (b u (1:X))) w) (congrArg (fun j : X => (T x (b j w))) (Eq.symm (e18282 y u z))))
theorem e18289 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (T x (y*(b (a z u (b u (1:X))) w))) (b y (1:X)) (K (a z u (b u (1:X))) w)) = (T x (b (b (y*(a u (b u (1:X)) z)) (1:X)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b y (1:X)) (K (a z u (b u (1:X))) w))) (e14050 x y (b (a z u (b u (1:X))) w)))) (e18288 x y z u w))
theorem e18290 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (T x (y*(b (a z u (b u (1:X))) w))) (b y (1:X)) (a z u (K (b u (1:X)) w))) = (T x (b (b (y*(a u (b u (1:X)) z)) (1:X)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x (y*(b (a z u (b u (1:X))) w))) (b y (1:X)) j)) (Eq.symm (e12590 z u (b u (1:X)) w)))) (e18289 x y z u w))
theorem e18291 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (T x (y*(b (a z u (b u (1:X))) w))) (b y (1:X)) (1:X)) = (T x (b (b (y*(a u (b u (1:X)) z)) (1:X)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T x (y*(b (a z u (b u (1:X))) w))) (b y (1:X)) j)) (e8284 z u w))) (e18290 x y z u w))
theorem e18292 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (b (y*(a z (b z (1:X)) u)) (1:X)) w)) = (T x (y*(b (a u z (b z (1:X))) w))) :=
  (Eq.symm (e12849 (T x (y*(b (a u z (b z (1:X))) w))) (b y (1:X)) (T x (b (b (y*(a z (b z (1:X)) u)) (1:X)) w)) (e18291 x y u z w)))
theorem e18293 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x ((y*(a z (b z (1:X)) u))*w)) = (T x (y*(b (a u z (b z (1:X))) w))) :=
  (e12526 (T x ((y*(a z (b z (1:X)) u))*w)) (T x (b (b (y*(a z (b z (1:X)) u)) (1:X)) w)) (T x (y*(b (a u z (b z (1:X))) w))) (Eq.symm (e14050 x (y*(a z (b z (1:X)) u)) w)) (e18292 x y z u w))
theorem e18294 [Identities X] [FlexibleAll X] (x y z u : X) : (T x ((y*((b y (1:X))*z))*(b (a z y (b y (1:X))) u))) = (T x (((y*(b y (1:X)))*z)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*u))) (e4587 y (b y (1:X)) z))) (e18293 x (y*((b y (1:X))*z)) y z u)))
theorem e18295 [Identities X] [FlexibleAll X] (x y z u : X) : (T x ((y*((b y (1:X))*z))*(b (a z y (b y (1:X))) u))) = (T x (z*u)) :=
  (Eq.trans (e18294 x y z u) (congrArg (fun j : X => (T x (j*u))) (e2072 y z)))
theorem e18296 [Identities X] [FlexibleAll X] (x y z u : X) : (T x ((L y z (b z (1:X)))*(b (a y z (b z (1:X))) u))) = (T x (y*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*(b (a y z (b z (1:X))) u)))) (e12732 z y))) (e18295 x z y u))
theorem e18297 [Identities X] [FlexibleAll X] (x y z u : X) : (T x ((L y z (b z (1:X)))*(b (a z z y) u))) = (T x (y*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((L y z (b z (1:X)))*(b j u)))) (e17036 y z))) (e18296 x y z u))
theorem e18298 [Identities X] [FlexibleAll X] (x y z u : X) : (T x ((L y z (b z (1:X)))*((a y z z)*u))) = (T x (y*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((L y z (b z (1:X)))*j))) (e18281 z y u))) (e18297 x y z u))
theorem e18299 [Identities X] [FlexibleAll X] (x y z u : X) : (T x ((a y z z)*((L y z (b z (1:X)))*u))) = (T x (y*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e18280 y z u))) (e18298 x y z u))
theorem e18300 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (T x ((K y (a z u w))*v5)) = v6 → (T x v5) = v6 :=
  fun h1 => (e12505 v5 x v6 (Eq.trans (Eq.symm (e13407 x y z u w v5)) h1))
theorem e18301 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (y*(a z u w))) = v5 → (T x ((a z u w)*y)) = v5 :=
  fun h1 => (e18300 x y z u w ((a z u w)*y) v5 (Eq.trans (congrArg (fun j : X => (T x j)) (e2881 y (a z u w))) h1))
theorem e18302 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a (L z y x) u u)) = w → (x*(y*(a z u u))) = w :=
  fun h1 => (e13194 x y (a z u u) w (Eq.trans (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e17719 z y x u))) h1))
theorem e18303 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x x (L (b (y*(K z u)) x) w v5)) = (a x x (L (s (K u z) y) w v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x (L j w v5))) (e15454 y z u))) (e17682 x (y*(K z u)) w v5)))
theorem e18304 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x x (L (s y z) u w)) = v5 → (a x x (L (b z y) u w)) = v5 :=
  fun h1 => (e17480 x (b z y) (b z (s y z)) u w v5 (Eq.trans (congrArg (fun j : X => (a x x (L j u w))) (e12944 z y)) h1))
theorem e18305 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a x x (L (b (y*(K z u)) x) w v5)) = v6 → (a x x (L (b y (K u z)) w v5)) = v6 :=
  fun h1 => (e18304 x (K u z) y w v5 v6 (Eq.trans (Eq.symm (e18303 x y z u w v5)) h1))
theorem e18306 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (a (L (x*(K y z)) u w) v5 v5) = v6 → (a v5 v5 (L (b x (K z y)) u w)) = v6 :=
  fun h1 => (e18305 v5 x y z u w v6 (Eq.trans (e17768 v5 (x*(K y z)) u w) h1))
theorem e18307 [Identities X] (x y z : X) : (s ((K x y)*z) y) = ((K x y)*(s z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((K x y)*z) j)) (e3461 y (s z y) x))) (e1577 (K x y) z y))
theorem e18308 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (s y z)) = (a x x (b z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (e43 y z))) (e17072 x (s y z) z)))
theorem e18309 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x (s ((K y z)*u) z)) = (a x x (b (T z y) u)) :=
  (Eq.trans (e18308 x ((K y z)*u) z) (congrArg (fun j : X => (a x x j)) (e4992 z y u)))
theorem e18310 [Identities X] [FlexibleAll X] (x y z u : X) : (a x x ((K y z)*(s u z))) = (a x x (b (T z y) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (e18307 y z u))) (e18309 x y z u))
theorem e18311 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x ((K y (K z u))*(s w (K y u)))) = (a x x (b (T (K y u) z) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x (j*(s w (K y u))))) (e2620 z y u))) (e18310 x z (K y u) w))
theorem e18312 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x ((K y (K z u))*(w*(K u y)))) = (a x x (b (T (K y u) z) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x ((K y (K z u))*j))) (e2795 w y u))) (e18311 x y z u w))
theorem e18313 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x ((K y (K z u))*(w*(K u y)))) = (a x x ((K (T u z) y)*w)) :=
  (Eq.trans (e18312 x y z u w) (congrArg (fun j : X => (a x x j)) (e16777 y u z w)))
theorem e18314 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x ((K y (K z u))*(w*(K u y)))) = (a x x ((K u (T y z))*w)) :=
  (Eq.trans (e18313 x y z u w) (congrArg (fun j : X => (a x x (j*w))) (e2562 u z y)))
theorem e18315 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x x ((K y (K z u))*w)) = (b x (L x x w)) :=
  (e12439 (a x x ((K y (K z u))*w)) (a x x w) (b x (L x x w)) (e13357 x x y z u w) (e17218 x w))
theorem e18316 [Identities X] [FlexibleAll X] (x y z : X) : (b x (L x x y)) = z → (a x x y) = z :=
  fun h1 => (e12442 x (a x x y) z (Eq.trans (congrArg (fun j : X => (b x j)) (e17217 x y)) h1))
theorem e18317 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x x ((K y (K z u))*w)) = v5 → (a x x w) = v5 :=
  fun h1 => (e18316 x w v5 (Eq.trans (Eq.symm (e18315 x y z u w)) h1))
theorem e18318 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x x ((K y (T z u))*w)) = v5 → (a x x (w*(K y z))) = v5 :=
  fun h1 => (e18317 x z u y (w*(K y z)) v5 (Eq.trans (e18314 x z u y w) h1))
theorem e18319 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x y) x (b x (1:X))) = z → (a y x (b x (1:X))) = z :=
  fun h1 => (e18066 x y z (Eq.trans (Eq.symm (e17036 (b x y) x)) h1))
theorem e18320 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (L x y (K z u)) w (b w (1:X))) = (a x w (b w (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j w (b w (1:X)))) (Eq.symm (e13160 x y z u)))) (e17593 x (a u y z) w))
theorem e18321 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (b ((K x y)*z) u) w (b w (1:X))) = (a (b z ((K y x)*u)) w (b w (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j w (b w (1:X)))) (e3731 z y x u))) (e18320 (b z ((K y x)*u)) z x y w))
theorem e18322 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a x y (K z u))) = (L x y (K z u)) :=
  (e12439 (x*(a x y (K z u))) (T x (a u y z)) (L x y (K z u)) (e15535 x y z u) (e13160 x y z u))
theorem e18323 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x y (b (x*y) z)) z) = (x*(y*(b (x*y) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (Eq.symm (e12675 x y (b (x*y) z))))) (e1772 (x*y) z (x*(y*(b (x*y) z)))))
theorem e18324 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (a (K x y) z (b ((K x y)*z) u)) u)) = ((T x y)*(z*(b ((K x y)*z) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e18323 (K x y) z u)))) (e2560 x y (z*(b ((K x y)*z) u))))
theorem e18325 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (a x y (K (b ((K x z)*y) u) z)) u)) = ((T x z)*(y*(b ((K x z)*y) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b j u))) (e9065 x z y (b ((K x z)*y) u)))) (e18324 x z y u))
theorem e18326 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (a x y (K z (b u ((K x z)*y)))) u)) = ((T x z)*(y*(b ((K x z)*y) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b (a x y j) u))) (e12525 ((K x z)*y) u z))) (e18325 x y z u))
theorem e18327 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (a x y (K z ((K x z)*(b u y)))) u)) = ((T x z)*(y*(b ((K x z)*y) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b (a x y j) u))) (e14216 z u x z y))) (e18326 x y z u))
theorem e18328 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*(z*(b ((K x y)*z) u))) = (x*(b (a x z (K y (b u z))) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b (a x z j) u))) (e2905 y x (b u z)))) (e18327 x z y u)))
theorem e18329 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*(z*(b ((K x y)*z) u))) = (x*(b (a x y (K z u)) u)) :=
  (Eq.trans (e18328 x y z u) (congrArg (fun j : X => (x*(b j u))) (e15534 x z y u)))
theorem e18330 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*(z*(b ((K x y)*z) u))) = (x*(u*(a u y (K z x)))) :=
  (Eq.trans (e18329 x y z u) (congrArg (fun j : X => (x*j)) (e18142 x y z u u)))
theorem e18331 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*(z*(b ((K x y)*z) u))) = (x*(L u y (K z x))) :=
  (Eq.trans (e18330 x y z u) (congrArg (fun j : X => (x*j)) (e18322 u y z x)))
theorem e18332 [Identities X] [FlexibleAll X] (x y z u w : X) : ((T x y)*z) = (x*(L u y (K w x))) → (w*(b ((K x y)*w) u)) = z :=
  fun h1 => (e24 (T x y) (w*(b ((K x y)*w) u)) z (Eq.trans (e18331 x y w u) (Eq.symm h1)))
theorem e18333 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z u))*z) = (T z (a x y u)) :=
  (Eq.symm (Eq.trans (e2563 z (a x y u)) (congrArg (fun j : X => (j*z)) (Eq.symm (e12601 x y z u)))))
theorem e18334 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b y z) (K u z)) = (a x u (K y z)) :=
  (Eq.symm (e13173 x u z y (a x (b y z) (K u z)) (e15583 x u z (b y z))))
theorem e18335 [Identities X] (x y z u : X) : ((K x (L y z u))*(K y x)) = (a y z (K x u)) :=
  (e12439 ((K x (L y z u))*(K y x)) (a u z (K y x)) (a y z (K x u)) (e7210 x y z u) (e9066 y z x u))
theorem e18336 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (K x (L y ((K z u)*w) v5)) = (K x (L y w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (L y j v5))) (e2557 w z u))) (e14586 x y w z (T u w) v5))
theorem e18337 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x ((K y z)*u) (K w v5)) = ((K w (L x u v5))*(K x w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x w))) (e18336 w x y z u v5))) (e18335 w x ((K y z)*u) v5)))
theorem e18338 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x ((K y z)*u) (K w v5)) = (a x u (K w v5)) :=
  (Eq.symm (e12439 (a x u (K w v5)) ((K w (L x u v5))*(K x w)) (a x ((K y z)*u) (K w v5)) (Eq.symm (e18335 w x u v5)) (e18337 x y z u w v5)))
theorem e18339 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z u)) = (a z u (K x y)) :=
  (e13295 u y x z (a z u (K x y)) (e15513 u y x z))
theorem e18340 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x ((K y z)*u) (K w v5)) = (a w v5 (K x u)) :=
  (e12439 (a x ((K y z)*u) (K w v5)) (a x u (K w v5)) (a w v5 (K x u)) (e18338 x y z u w v5) (e18339 w v5 x u))
theorem e18341 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (a (K x y) (b (K x y) z) (b z u)) u)) = ((T x y)*((b (K x y) z)*(b z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e15542 (K x y) z u)))) (e2560 x y ((b (K x y) z)*(b z u))))
theorem e18342 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (a (K x y) ((K y x)*z) (b z u)) u)) = ((T x y)*((b (K x y) z)*(b z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b (a (K x y) j (b z u)) u))) (e2524 x y z))) (e18341 x y z u))
theorem e18343 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (a x ((K y x)*z) (K (b z u) y)) u)) = ((T x y)*((b (K x y) z)*(b z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b j u))) (e9065 x y ((K y x)*z) (b z u)))) (e18342 x y z u))
theorem e18344 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (a x ((K y x)*z) (K y (b u z))) u)) = ((T x y)*((b (K x y) z)*(b z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b (a x ((K y x)*z) j) u))) (e12525 z u y))) (e18343 x y z u))
theorem e18345 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*((b (K x y) z)*(b z u))) = (x*(b (a y (b u z) (K x z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b j u))) (e18340 x y x z y (b u z)))) (e18344 x y z u)))
theorem e18346 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*((b (K x y) z)*(b z u))) = (x*(b (a y x (K u z)) u)) :=
  (Eq.trans (e18345 x y z u) (congrArg (fun j : X => (x*(b j u))) (e18334 y u z x)))
theorem e18347 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*((b (K x y) z)*(b z u))) = (x*((a z x (K u y))*u)) :=
  (Eq.trans (e18346 x y z u) (congrArg (fun j : X => (x*j)) (e14546 y x u z u)))
theorem e18348 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*((b (K x y) z)*(b z u))) = (x*(T u (a z x y))) :=
  (Eq.trans (e18347 x y z u) (congrArg (fun j : X => (x*j)) (e18333 z x u y)))
theorem e18349 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*(((K y x)*z)*(b z u))) = (x*(T u (a z x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(j*(b z u)))) (e2524 x y z))) (e18348 x y z u))
theorem e18350 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*(((K y x)*z)*(b z u))) = (x*(L u y (K z x))) :=
  (Eq.trans (e18349 x y z u) (congrArg (fun j : X => (x*j)) (Eq.symm (e15531 u y z x))))
theorem e18351 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x y)*z)*(b z u)) = (z*(b ((K y x)*z) u)) :=
  (Eq.symm (e18332 y x (((K x y)*z)*(b z u)) u z (e18350 y x z u)))
theorem e18352 [Identities X] [FlexibleAll X] (x y z u : X) : (s (K x y) (b z (b u (1:X)))) = ((K x y)*(s u (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (K x y) j)) (e13113 u z))) (e15452 x y (s u (b z (1:X)))))
theorem e18353 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(y*(K z u))) (1:X)) = ((s (K u z) y)*(b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e15454 y z u))) (e13109 (y*(K z u)) x)))
theorem e18354 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (b y (1:X)))*(K z (L u (s x y) y))) = (y*((s x y)*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (L u (s x y) y)))) (Eq.symm (e13233 x y)))) (e12559 y (s x y) z u))
theorem e18355 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (b y (1:X)))*(K z (L u (b y x) y))) = (y*((s x y)*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (b y (1:X)))*(K z j))) (e7228 u x y))) (e18354 x y z u))
theorem e18356 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (b y (1:X)))*(K z (L u x y))) = (y*((s x y)*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (b y (1:X)))*j)) (e13554 z u y x))) (e18355 x y z u))
theorem e18357 [Identities X] [FlexibleAll X] (x y z : X) : (b ((T x y)*z) (b y ((x*y)*z))) = (a y (T x y) z) :=
  (Eq.symm (Eq.trans (e13206 y (T x y) z) (congrArg (fun j : X => (b ((T x y)*z) (b y (j*z)))) (e23 y x))))
theorem e18358 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b ((T y x)*z) (b x ((y*x)*z))) :=
  (Eq.symm (e12526 (b ((T y x)*z) (b x ((y*x)*z))) (a x (T y x) z) (a x y z) (e18357 y x z) (e14871 x y z)))
theorem e18359 [Identities X] [FlexibleAll X] (x y z : X) : (((T x y)*z)*(a y x z)) = (b y ((x*y)*z)) :=
  (e12642 ((T x y)*z) (b y ((x*y)*z)) (a y x z) (Eq.symm (e18358 y x z)))
theorem e18360 [Identities X] [FlexibleAll X] (x y z u : X) : (((T x y)*(K z u))*(a u y (K z x))) = (b y ((x*y)*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((T x y)*(K z u))*j)) (e15513 y x z u))) (e18359 x y (K z u)))
theorem e18361 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z (b y u))) = (a x (K y u) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j z)) (e12514 y u))) (e16744 x y (b y u) z)))
theorem e18362 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z (b y u))) = (a x y (K z u)) :=
  (Eq.symm (e12439 (a x y (K z u)) (a x (K y u) z) (a x y (K z (b y u))) (Eq.symm (e16744 x y u z)) (e18361 x y z u)))
theorem e18363 [FlexibleAll X] (x y z : X) : (s ((T x y)*z) (a (b y x) y z)) = ((b y x)*(y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (j*z) (a (b y x) y z))) (Eq.symm (e12473 x y)))) (e4623 (b y x) y z))
theorem e18364 [Identities X] [FlexibleAll X] (x y z u : X) : (((T x y)*(K z u))*(a u y (K z (b y x)))) = ((b y x)*(y*(K z u))) :=
  (Eq.symm (e12526 ((b y x)*(y*(K z u))) (s ((T x y)*(K z u)) (a (b y x) y (K z u))) (((T x y)*(K z u))*(a u y (K z (b y x)))) (Eq.symm (e18363 x y (K z u))) (e14543 ((T x y)*(K z u)) (b y x) y z u)))
theorem e18365 [Identities X] [FlexibleAll X] (x y z u : X) : (((T x y)*(K z u))*(a u y (K z x))) = ((b y x)*(y*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((T x y)*(K z u))*j)) (e18362 u y z x))) (e18364 x y z u))
theorem e18366 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((y*x)*(K z u))) = ((b x y)*(x*(K z u))) :=
  (e12526 (b x ((y*x)*(K z u))) (((T y x)*(K z u))*(a u x (K z y))) ((b x y)*(x*(K z u))) (Eq.symm (e18360 y x z u)) (e18365 y x z u))
theorem e18367 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y (K z u))*(K x y)) = (K x (L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x y))) (e15583 x z u y))) (e13695 x z u y))
theorem e18368 [Identities X] [FlexibleAll X] (x y z u : X) : (((T x y)*(K z u))*(a z u (K y x))) = (b y ((x*y)*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((T x y)*(K z u))*j)) (e18339 y x z u))) (e18359 x y (K z u)))
theorem e18369 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*((a z u (K y x))*(K z u))) = (b y ((x*y)*(K z u))) :=
  (e12526 ((T x y)*((a z u (K y x))*(K z u))) (((T x y)*(K z u))*(a z u (K y x))) (b y ((x*y)*(K z u))) (Eq.symm (e14685 (T x y) z u z u y x)) (e18368 x y z u))
theorem e18370 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T x y) (b y ((x*y)*(K z u)))) = ((a z u (K y x))*(K z u)) :=
  (e117 (T x y) ((a z u (K y x))*(K z u)) (b y ((x*y)*(K z u))) (e18369 x y z u))
theorem e18371 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T x y) (b y ((x*y)*(K z u)))) = (K z (L u y x)) :=
  (Eq.symm (e12439 (K z (L u y x)) ((a z u (K y x))*(K z u)) (b (T x y) (b y ((x*y)*(K z u)))) (Eq.symm (e18367 z u y x)) (e18370 x y z u)))
theorem e18372 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T x y) ((b y x)*(y*(K z u)))) = (K z (L u y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e18366 y x z u))) (e18371 x y z u))
theorem e18373 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((s x y)*(y*(K z u)))) = (K z (L u y x)) :=
  (e18019 x y (y*(K z u)) (K z (L u y x)) (e18372 x y z u))
theorem e18374 [Identities X] [FlexibleAll X] (x y z u : X) : (L (K x y) z (b z u)) = (K x (L y z u)) :=
  (e16845 u z (K x y) (K x (L y z u)) (e18373 u z x y))
theorem e18375 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L y z (b z u))) = (K x (L y z u)) :=
  (e13452 x y z (b z u) (K x (L y z u)) (e18374 x y z u))
theorem e18376 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*(K z (L u y (b y x)))) = ((b y x)*(y*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (L u y (b y x))))) (Eq.symm (e12473 x y)))) (e12559 (b y x) y z u))
theorem e18377 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (b y (1:X)))*(K z (L u (b y (1:X)) (b (b y (1:X)) x)))) = ((b (b y (1:X)) x)*(b ((b (K z u) (1:X))*y) (1:X))) :=
  (Eq.trans (e18376 x (b y (1:X)) z u) (congrArg (fun j : X => ((b (b y (1:X)) x)*j)) (Eq.symm (e13108 (K z u) y))))
theorem e18378 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (b y (1:X)))*(K z (L u y (b (b (b y (1:X)) x) (1:X))))) = ((b (b y (1:X)) x)*(b ((b (K z u) (1:X))*y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (b y (1:X)))*j)) (e15457 z u y (b (b y (1:X)) x)))) (e18377 x y z u))
theorem e18379 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (b y (1:X)))*(K z (L u y (s (b x (1:X)) y)))) = ((b (b y (1:X)) x)*(b ((b (K z u) (1:X))*y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (b y (1:X)))*(K z (L u y j)))) (e17041 y x))) (e18378 x y z u))
theorem e18380 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (b y (1:X)))*(K z (L u y (b y (b x (1:X)))))) = ((b (b y (1:X)) x)*(b ((b (K z u) (1:X))*y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (b y (1:X)))*(K z j))) (e12552 u y (b x (1:X))))) (e18379 x y z u))
theorem e18381 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (b y (1:X)))*(K z (L u y (b y (b x (1:X)))))) = ((b (b y (1:X)) x)*(b ((K u z)*y) (1:X))) :=
  (Eq.trans (e18380 x y z u) (congrArg (fun j : X => ((b (b y (1:X)) x)*(b (j*y) (1:X)))) (e2399 z u)))
theorem e18382 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (b y (1:X)))*(K z (L u y (b y (b x (1:X)))))) = ((b (b y (1:X)) x)*(b y (K z u))) :=
  (Eq.trans (e18381 x y z u) (congrArg (fun j : X => ((b (b y (1:X)) x)*j)) (e13860 u z y)))
theorem e18383 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (b y (1:X)))*(K z (L u y (b x (1:X))))) = ((b (b y (1:X)) x)*(b y (K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (b y (1:X)))*j)) (e18375 z u y (b x (1:X))))) (e18382 x y z u))
theorem e18384 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (b y (1:X)))*(K z (L u x y))) = ((b (b y (1:X)) x)*(b y (K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (b y (1:X)))*j)) (e16430 z u y x))) (e18383 x y z u))
theorem e18385 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (b x (1:X)) y)*(b x (K z u))) = (x*((s y x)*(K z u))) :=
  (Eq.symm (e12526 (x*((s y x)*(K z u))) ((T y (b x (1:X)))*(K z (L u y x))) ((b (b x (1:X)) y)*(b x (K z u))) (Eq.symm (e18356 y x z u)) (e18384 y x z u)))
theorem e18386 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (b x (1:X)) (T y x))*(b x (K z u))) = (x*((b x y)*(K z u))) :=
  (Eq.trans (e18385 x (T y x) z u) (congrArg (fun j : X => (x*(j*(K z u)))) (e12875 y x)))
theorem e18387 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x (b y (1:X)))*(b y (K z u))) = (y*((b y x)*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y (K z u)))) (e17159 y x))) (e18386 y x z u))
theorem e18388 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b y (K z u))) (1:X)) = (((K u z)*y)*(b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e13367 y z u))) (e13109 (b y (K z u)) x)))
theorem e18389 [Identities X] [FlexibleAll X] (x y z u : X) : (((b (K x y) (1:X))*z)*(b u (1:X))) = (b (u*(b z (K x y))) (1:X)) :=
  (Eq.symm (Eq.trans (e18388 u z x y) (congrArg (fun j : X => ((j*z)*(b u (1:X)))) (Eq.symm (e2399 x y)))))
theorem e18390 [Identities X] [FlexibleAll X] (x y z u : X) : (((b (K x y) (1:X))*z)*(b (s u (b z (1:X))) (1:X))) = (b (z*((b z u)*(K x y))) (1:X)) :=
  (Eq.trans (e18389 x y z (s u (b z (1:X)))) (congrArg (fun j : X => (b j (1:X))) (e18387 u z x y)))
theorem e18391 [Identities X] [FlexibleAll X] (x y z u : X) : (((b (K x y) (1:X))*z)*(b (s u (b z (1:X))) (1:X))) = ((s (K y x) (b z u))*(b z (1:X))) :=
  (Eq.symm (e12439 ((s (K y x) (b z u))*(b z (1:X))) (b (z*((b z u)*(K x y))) (1:X)) (((b (K x y) (1:X))*z)*(b (s u (b z (1:X))) (1:X))) (Eq.symm (e18353 z (b z u) x y)) (e18390 x y z u)))
theorem e18392 [Identities X] [FlexibleAll X] (x y z u : X) : (((b (K x y) (1:X))*z)*(b (s (b u (1:X)) (b z (1:X))) (1:X))) = (((K y x)*(s u (b z (1:X))))*(b z (1:X))) :=
  (Eq.trans (e18391 x y z (b u (1:X))) (congrArg (fun j : X => (j*(b z (1:X)))) (e18352 y x z u)))
theorem e18393 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x y)*z)*(b (s (b u (1:X)) (b z (1:X))) (1:X))) = (((K x y)*(s u (b z (1:X))))*(b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*z)*(b (s (b u (1:X)) (b z (1:X))) (1:X)))) (e2399 y x))) (e18392 y x z u))
theorem e18394 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x y)*(s z (b u (1:X))))*(b u (1:X))) = (((K x y)*u)*(b (b (b u z) (1:X)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*u)*(b j (1:X)))) (e17221 z u))) (e18393 x y u z)))
theorem e18395 [Identities X] [FlexibleAll X] (x y z u : X) : (((K x y)*(s z (b u (1:X))))*(b u (1:X))) = (((K x y)*u)*(b u z)) :=
  (Eq.trans (e18394 x y z u) (congrArg (fun j : X => (((K x y)*u)*j)) (e12437 (b u z))))

end AimBound.Cert
