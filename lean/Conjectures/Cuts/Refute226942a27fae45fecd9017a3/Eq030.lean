import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq029

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:2849. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e16845 [Identities X] (x y z u : X) : (b x ((s x y)*(y*z))) = u → (L z y (b y x)) = u :=
  fun h1 => (e12442 x (L z y (b y x)) u (Eq.trans (congrArg (fun j : X => (b x j)) (e14662 x z y)) h1))
theorem e16846 [Identities X] (x y z u : X) : (L x y (s z y)) = u → (L x y (b y z)) = u :=
  fun h1 => (e16845 z y x u (Eq.trans (e3768 z y x) h1))
theorem e16847 (x y z : X) : (L x y (s z (y*x))) = (b ((s z (y*x))*y) z) :=
  (Eq.trans (e30 x y (s z (y*x))) (congrArg (fun j : X => (b ((s z (y*x))*y) j)) (e17 z (y*x))))
theorem e16848 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (s z (y*x))) = (L x y (b (y*x) z)) :=
  (e12439 (L x y (s z (y*x))) (b ((s z (y*x))*y) z) (L x y (b (y*x) z)) (e16847 x y z) (e16844 x y z))
theorem e16849 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((R x y z)*u) u) = ((R (T x u) y z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (e56 u x y z))) (e12464 u (R (T x u) y z)))
theorem e16850 [FlexibleAll X] (x y z : X) : (b ((R (T x y) y z)*y) ((T (x*y) y)*z)) = (L z y (R (T x y) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((R (T x y) y z)*y) (j*z))) (Eq.symm (e12921 x y)))) (e7665 (T x y) y z))
theorem e16851 [Identities X] [FlexibleAll X] (x y z : X) : (b (T ((R x y z)*y) y) ((T (x*y) y)*z)) = (L z y (R (T x y) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((T (x*y) y)*z))) (Eq.symm (e16849 x y z y)))) (e16850 x y z))
theorem e16852 [Identities X] (x y z u w : X) : (L x y (R (T z y) u w)) = (L x y (R z u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e55 z y u w)))) (e5149 x y (R z u w)))
theorem e16853 [Identities X] [FlexibleAll X] (x y z : X) : (b (T ((R x y z)*y) y) ((T (x*y) y)*z)) = (L z y (R x y z)) :=
  (e12526 (b (T ((R x y z)*y) y) ((T (x*y) y)*z)) (L z y (R (T x y) y z)) (L z y (R x y z)) (e16851 x y z) (e16852 z y x y z))
theorem e16854 [Identities X] (x y z u : X) : (L (b (T x y) (R (b y (x*y)) z u)) x y) = ((b (x*y) y)*(R (b (b (x*y) y) (1:X)) z u)) :=
  (Eq.symm (e12439 ((b (x*y) y)*(R (b (b (x*y) y) (1:X)) z u)) (b (x*y) (y*(R (b y (x*y)) z u))) (L (b (T x y) (R (b y (x*y)) z u)) x y) (e7311 (x*y) y z u) (e12753 x y (R (b y (x*y)) z u))))
theorem e16855 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (T x y) (R (b y (x*y)) z u)) x y) = ((b y (b x y))*(R (b (b (x*y) y) (1:X)) z u)) :=
  (Eq.trans (e16854 x y z u) (congrArg (fun j : X => (j*(R (b (b (x*y) y) (1:X)) z u))) (e12765 x y)))
theorem e16856 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (T x y) (R (b y (x*y)) z u)) x y) = ((b y (b x y))*(R (b (b y (b x y)) (1:X)) z u)) :=
  (Eq.trans (e16855 x y z u) (congrArg (fun j : X => ((b y (b x y))*(R (b j (1:X)) z u))) (e12765 x y)))
theorem e16857 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (T x y) (R (b y (x*y)) z u)) x y) = (b y ((b x y)*(R (b (b x y) y) z u))) :=
  (Eq.symm (e12439 (b y ((b x y)*(R (b (b x y) y) z u))) ((b y (b x y))*(R (b (b y (b x y)) (1:X)) z u)) (L (b (T x y) (R (b y (x*y)) z u)) x y) (Eq.symm (e7311 y (b x y) z u)) (e16856 x y z u)))
theorem e16858 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (T x y) (R (b y (x*y)) z u)) x y) = (b y ((R x z u)*(b x y))) :=
  (Eq.trans (e16857 x y z u) (congrArg (fun j : X => (b y j)) (e1367 x y z u)))
theorem e16859 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (T x y) (R (T x y) z u)) x y) = (b y ((R x z u)*(b x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (T x y) (R j z u)) x y)) (Eq.symm (e13 x y)))) (e16858 x y z u))
theorem e16860 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) (y*(R (T x y) z u))) = (b y ((R x z u)*(b x y))) :=
  (e12526 (b (x*y) (y*(R (T x y) z u))) (L (b (T x y) (R (T x y) z u)) x y) (b y ((R x z u)*(b x y))) (Eq.symm (e12753 x y (R (T x y) z u))) (e16859 x y z u))
theorem e16861 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) ((R x z u)*y)) = (b y ((R x z u)*(b x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e56 y x z u))) (e16860 x y z u))
theorem e16862 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (x*y) ((R x z u)*y)) = (b y w) → ((R x z u)*(b x y)) = w :=
  fun h1 => (e12576 y ((R x z u)*(b x y)) w (Eq.trans (Eq.symm (e16861 x y z u)) h1))
theorem e16863 [Identities X] (x y z u : X) : ((s x (y*x))*(R (b (s x (y*x)) (1:X)) z u)) = (s (x*(R (T y x) z u)) (y*x)) :=
  (Eq.trans (e1509 x (y*x) z u) (congrArg (fun j : X => (s (x*(R j z u)) (y*x))) (Eq.symm (e13 y x))))
theorem e16864 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (s x y))*(R (b (s x (y*x)) (1:X)) z u)) = (s (x*(R (T y x) z u)) (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b (s x (y*x)) (1:X)) z u))) (e12881 x y))) (e16863 x y z u))
theorem e16865 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (s x y))*(R (b (b x (s x y)) (1:X)) z u)) = (s (x*(R (T y x) z u)) (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (s x y))*(R (b j (1:X)) z u))) (e12881 x y))) (e16864 x y z u))
theorem e16866 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((s x y)*(R (b (s x y) x) z u))) = (s (x*(R (T y x) z u)) (y*x)) :=
  (e12526 (b x ((s x y)*(R (b (s x y) x) z u))) ((b x (s x y))*(R (b (b x (s x y)) (1:X)) z u)) (s (x*(R (T y x) z u)) (y*x)) (Eq.symm (e7311 x (s x y) z u)) (e16865 x y z u))
theorem e16867 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(R (T y x) z u)) (y*x)) = (b x ((s x y)*(R y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((s x y)*(R j z u)))) (e97 x y))) (e16866 x y z u)))
theorem e16868 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((R x y z)*u) (x*u)) = (b u ((s u x)*(R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*u))) (e56 u x y z))) (e16867 u x y z))
theorem e16869 [Identities X] [FlexibleAll X] (x y : X) : (K (x*y) y) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e15 x y))) (e15221 (x*y) y)))
theorem e16870 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(a y z (K x u))) = w → (T x (a z u y)) = w :=
  fun h1 => (e13548 x z u y w (Eq.trans (congrArg (fun j : X => (x*j)) (e15513 z u x y)) h1))
theorem e16871 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a z u (K x y))) = w → (T (x*y) (a u y z)) = w :=
  fun h1 => (e16870 (x*y) z u y w (Eq.trans (congrArg (fun j : X => ((x*y)*(a z u j))) (e16869 x y)) h1))
theorem e16872 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a z u (K x w))) = ((T x (a u w z))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e15513 u w x z))) (e13395 x y u w z))
theorem e16873 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*y) (a z y u)) = ((T x (a z y u))*y) :=
  (e16871 x y u z ((T x (a z y u))*y) (e16872 x y u z y))
theorem e16874 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*y) (a z y u)) = ((L x (K z u) y)*y) :=
  (Eq.trans (e16873 x y z u) (congrArg (fun j : X => (j*y)) (Eq.symm (e16822 x z u y))))
theorem e16875 [Identities X] [FlexibleAll X] (x y z u : X) : (L (x*y) (K z u) y) = ((L x (K z u) y)*y) :=
  (e12526 (L (x*y) (K z u) y) (T (x*y) (a z y u)) ((L x (K z u) y)*y) (e16822 (x*y) z u y) (e16874 x y z u))
theorem e16876 [Identities X] [FlexibleAll X] (x y z : X) : (L (x*y) (K z x) y) = (x*y) :=
  (Eq.trans (e16875 x y z x) (congrArg (fun j : X => (j*y)) (e2471 x z y)))
theorem e16877 [Identities X] [FlexibleAll X] (x y z : X) : (L (x*y) z (K x y)) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*y) z j)) (e12907 x y))) (e3461 (x*y) z x))
theorem e16878 [Identities X] [FlexibleAll X] (x y z u : X) : ((a x y z)*(L u z (K x y))) = (u*(a x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y z)*j)) (Eq.symm (e15531 u z x y)))) (e23 (a x y z) u))
theorem e16879 [Identities X] [FlexibleAll X] (x y z : X) : ((a x y z)*(x*y)) = ((x*y)*(a x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y z)*j)) (e16877 x y z))) (e16878 x y z (x*y)))
theorem e16880 [Identities X] [FlexibleAll X] (x y z : X) : (T (a x y z) (b (x*y) (1:X))) = (a x y z) :=
  (e12612 (T (a x y z) (b (x*y) (1:X))) (x*y) ((x*y)*(a x y z)) (a x y z) (e13243 (a x y z) (x*y)) (e16879 x y z))
theorem e16881 [Identities X] [FlexibleAll X] (x y z : X) : (s (a x y z) (x*y)) = (b (x*y) (a x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (e16880 x y z))) (e13863 (x*y) (a x y z))))
theorem e16882 [FlexibleAll X] (x y z : X) : (s (x*y) x) = z → (x*(s y x)) = z :=
  fun h1 => (e12595 x (x*(s y x)) z (Eq.trans (congrArg (fun j : X => (s (x*j) x)) (e12465 x y)) h1))
theorem e16883 [Identities X] (x y z : X) : ((K x (L (y*z) z y))*(y*(z*x))) = ((L x z y)*(y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(z*x)))) (e7216 x z y (y*z)))) (e2963 x z y))
theorem e16884 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (y*z))*(y*(z*x))) = ((L x z y)*(y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(z*x)))) (e14205 x y z))) (e16883 x y z))
theorem e16885 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b ((K z (x*y))*(x*(y*z))) (z*(x*y))) :=
  (e12439 (a x y z) (b (x*(y*z)) ((x*y)*z)) (b ((K z (x*y))*(x*(y*z))) (z*(x*y))) (e267 x y z) (e15818 z (x*y) (x*(y*z))))
theorem e16886 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (b ((L z y x)*(x*y)) (z*(x*y))) :=
  (Eq.trans (e16885 x y z) (congrArg (fun j : X => (b j (z*(x*y)))) (e16884 z x y)))
theorem e16887 [Identities X] [FlexibleAll X] (x y z : X) : (x*(b (L x y z) (z*y))) = ((z*y)*(a z y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((z*y)*j)) (Eq.symm (e16886 z y x)))) (e13199 (z*y) x y z)))
theorem e16888 [FlexibleAll X] (x y z : X) : (T (L x (b y (1:X)) y) y) = z → (((b y (1:X))*x)*y) = z :=
  fun h1 => (e12581 y ((b y (1:X))*x) z (Eq.trans (congrArg (fun j : X => (T j y)) (e246 y x)) h1))
theorem e16889 [Identities X] [FlexibleAll X] (x y z : X) : (T (T (L x (b y (1:X)) y) z) y) = (T (((b y (1:X))*x)*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T j z) y)) (e246 y x))) (e13001 y ((b y (1:X))*x) z))
theorem e16890 [Identities X] [FlexibleAll X] (x y z : X) : (T (L (T x y) (b z (1:X)) z) z) = (T (((b z (1:X))*x)*z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (Eq.symm (e41 x y (b z (1:X)) z)))) (e16889 x z y))
theorem e16891 [Identities X] [FlexibleAll X] (x y z : X) : (T (((b x (1:X))*y)*x) z) = (((b x (1:X))*(T y z))*x) :=
  (Eq.symm (e16888 (T y z) x (T (((b x (1:X))*y)*x) z) (e16890 y z x)))
theorem e16892 [Identities X] [FlexibleAll X] (x y z : X) : (T (((b x (1:X))*y)*x) z) = ((b x (1:X))*((T y z)*x)) :=
  (e12526 (T (((b x (1:X))*y)*x) z) (((b x (1:X))*(T y z))*x) ((b x (1:X))*((T y z)*x)) (e16891 x y z) (e12706 x (T y z)))
theorem e16893 [Identities X] [FlexibleAll X] (x y z : X) : (T ((b x (1:X))*(y*x)) z) = ((b x (1:X))*((T y z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e12706 x y))) (e16892 x y z))
theorem e16894 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((b x (1:X))*(y*x)) z) = ((b x (1:X))*u) → ((T y z)*x) = u :=
  fun h1 => (e24 (b x (1:X)) ((T y z)*x) u (Eq.trans (Eq.symm (e16893 x y z)) h1))
theorem e16895 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (a x y x) z u) = (a w v5 w) :=
  (e230 u z (a w v5 w) (a x y x) (e13429 u z w v5 x y))
theorem e16896 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (R x z u)) = (L x w x) :=
  (Eq.symm (e12439 (L x w x) x (L x y (R x z u)) (e12457 x w) (e12822 x y z u)))
theorem e16897 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (R (L x y x) z u) = (L (R x z u) w (R x v5 v6)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e16896 x w v5 v6 y))) (e168 x w (R x v5 v6) z u))
theorem e16898 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (L (R x y z) u (R x w v5)) = (L (R x y z) v6 x) :=
  (Eq.symm (e12526 (L (R x y z) v6 x) (R (L x v6 x) y z) (L (R x y z) u (R x w v5)) (Eq.symm (e168 x v6 x y z)) (e16897 x v6 y z u w v5)))
theorem e16899 (x y z u : X) : (b x y) = z → (b u y) = z → x = u :=
  fun h k => canB₂ (h.trans k.symm)
theorem e16900 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y x) = (b (L z u z) z) :=
  (e16899 (a x y x) z (L z u z) (b (L z u z) z) (Eq.symm (e13707 z u x y)) (e5825 z u z))
theorem e16901 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y x) = (b (L (R z u w) v5 z) (R z u w)) :=
  (Eq.trans (e16900 x y (R z u w) (1:X)) (congrArg (fun j : X => (b j (R z u w))) (e16898 z u w (1:X) u w v5)))
theorem e16902 (x y z : X) : (a x y z) = (L (b (L z y x) z) (L z y x) (x*y)) :=
  (e12439 (a x y z) (b (x*(y*z)) ((x*y)*z)) (L (b (L z y x) z) (L z y x) (x*y)) (e267 x y z) (e3506 z y x z))
theorem e16903 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (a x y x) (L (R z u w) v5 z) (z*v5)) = (a z v5 (R z u w)) :=
  (Eq.symm (Eq.trans (e16902 z v5 (R z u w)) (congrArg (fun j : X => (L j (L (R z u w) v5 z) (z*v5))) (Eq.symm (e16901 x y z u w v5)))))
theorem e16904 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (R x z u)) = (a w v5 w) :=
  (Eq.symm (e12526 (a w v5 w) (L (a (1:X) (1:X) (1:X)) (L (R x z u) y x) (x*y)) (a x y (R x z u)) (Eq.symm (e16895 (1:X) (1:X) (L (R x z u) y x) (x*y) w v5)) (e16903 (1:X) (1:X) x z u y)))
theorem e16905 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y (R x z u)) = ((K w v5)*(K (w*v5) w)) :=
  (e12526 (a x y (R x z u)) (a (1:X) (1:X) (1:X)) ((K w v5)*(K (w*v5) w)) (e16904 x y z u (1:X) (1:X)) (e15846 (1:X) (1:X) w v5))
theorem e16906 [Identities X] (x y z u : X) : ((K x y)*(K y z)) = u → ((K y z)*(K x y)) = u :=
  fun h1 => (e12580 (K x y) (K y z) u (Eq.trans (congrArg (fun j : X => ((K x y)*j)) (e2719 y z x)) h1))
theorem e16907 [Identities X] (x y z u : X) : ((K ((R x y z)*u) x)*(K x u)) = (a x u (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x u))) (Eq.symm (e7570 x y z u)))) (e5564 u x y z))
theorem e16908 [Identities X] (x y z u : X) : ((K x y)*(K ((R x z u)*y) x)) = (a x y (R x z u)) :=
  (e16906 ((R x z u)*y) x y (a x y (R x z u)) (e16907 x z u y))
theorem e16909 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((R x y z)*u) x) = (K (x*u) x) :=
  (Eq.symm (e12425 (K x u) (K (x*u) x) (a x u (R x y z)) (K ((R x y z)*u) x) (Eq.symm (e16905 x u y z x u)) (e16908 x u y z)))
theorem e16910 [Identities X] [FlexibleAll X] (x y z u : X) : (K ((R x y z)*u) x) = (K u x) :=
  (Eq.symm (e12439 (K u x) (K (x*u) x) (K ((R x y z)*u) x) (Eq.symm (e12585 x u)) (e16909 x y z u)))
theorem e16911 [Identities X] [FlexibleAll X] (x y z u : X) : (((R x y z)*u)*(K u x)) = (T ((R x y z)*u) x) :=
  (Eq.symm (Eq.trans (e2349 ((R x y z)*u) x) (congrArg (fun j : X => (((R x y z)*u)*j)) (e16910 x y z u))))
theorem e16912 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((R x y z)*u) x) = ((R x y z)*(T u x)) :=
  (Eq.symm (e12930 (R x y z) u x (T ((R x y z)*u) x) (e16911 x y z u)))
theorem e16913 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((R (b x (1:X)) (b y (1:X)) (b z (1:X)))*u) (b x (1:X))) = ((b (L x y z) (1:X))*(T u (b x (1:X)))) :=
  (Eq.trans (e16912 (b x (1:X)) (b y (1:X)) (b z (1:X)) u) (congrArg (fun j : X => (j*(T u (b x (1:X))))) (e13120 x y z)))
theorem e16914 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((b (L x y z) (1:X))*u) (b x (1:X))) = ((b (L x y z) (1:X))*(T u (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*u) (b x (1:X)))) (e13120 x y z))) (e16913 x y z u))
theorem e16915 [Identities X] [FlexibleAll X] (x y z u : X) : (T (x*(L y z u)) (b y (1:X))) = ((T x (b y (1:X)))*(L y z u)) :=
  (Eq.symm (e16894 (L y z u) x (b y (1:X)) (T (x*(L y z u)) (b y (1:X))) (e16914 y z u (x*(L y z u)))))
theorem e16916 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b (L x y z) u) (b x (1:X))) = (b (L x y z) (T u (b x (1:X)))) :=
  (Eq.symm (e5120 (L x y z) u (b x (1:X)) (T (b (L x y z) u) (b x (1:X))) (e16915 (b (L x y z) u) x y z)))
theorem e16917 [Identities X] [FlexibleAll X] (x y z : X) : (s x (T y (b z y))) = ((s x y)*(K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*j)) (e12954 z y))) (e5349 x y (b z y))))
theorem e16918 [Identities X] [FlexibleAll X] (x y z : X) : (b (s x (T y (b z y))) x) = (T y (b z (1:X))) :=
  (e12439 (b (s x (T y (b z y))) x) (T y (b z y)) (T y (b z (1:X))) (e97 x (T y (b z y))) (e12558 y z))
theorem e16919 [Identities X] [FlexibleAll X] (x y z : X) : (b ((s x y)*(K y z)) x) = (T y (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e16917 x y z))) (e16918 x y z))
theorem e16920 (x y z u : X) : (b (x*y) z) = u → (L (b y (b x z)) y x) = u :=
  fun h1 => (e12499 x y (b y (b x z)) u (Eq.trans (congrArg (fun j : X => (b (x*y) j)) (e211 x y z)) h1))
theorem e16921 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (b (b y (1:X)) (1:X))) x (b y (1:X))) = ((b x (1:X))*y) :=
  (e16920 (b y (1:X)) x (1:X) ((b x (1:X))*y) (e13108 y x))
theorem e16922 [Identities X] [FlexibleAll X] (x y : X) : (L (b x y) x (b y (1:X))) = ((b x (1:X))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x j) x (b y (1:X)))) (e12437 y))) (e16921 x y))
theorem e16923 [Identities X] [FlexibleAll X] (x y z u : X) : (L (K (L x y z) u) (L x y z) (b (L (T x u) y z) (1:X))) = ((b (L x y z) (1:X))*(L (T x u) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (L x y z) (b (L (T x u) y z) (1:X)))) (e3538 x y z u))) (e16922 (L x y z) (L (T x u) y z)))
theorem e16924 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L x y z) (1:X))*(L (T x u) y z)) = (K (L x y z) u) :=
  (Eq.symm (e12526 (K (L x y z) u) (L (K (L x y z) u) (L x y z) (b (L (T x u) y z) (1:X))) ((b (L x y z) (1:X))*(L (T x u) y z)) (Eq.symm (e2440 (L x y z) u (b (L (T x u) y z) (1:X)))) (e16923 x y z u)))
theorem e16925 [Identities X] (x y z u : X) : (b (L x y z) (L (x*(K u x)) y z)) = (K u (L x y z)) :=
  (Eq.symm (Eq.trans (e3709 u (L x y z)) (congrArg (fun j : X => (b (L x y z) j)) (Eq.symm (e3131 x u y z)))))
theorem e16926 [Identities X] [FlexibleAll X] (x y z u : X) : (L (K x (L y z u)) (L y z u) (b (L (y*(K x y)) z u) (1:X))) = ((b (L y z u) (1:X))*(L (y*(K x y)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (L y z u) (b (L (y*(K x y)) z u) (1:X)))) (e16925 y z u x))) (e16922 (L y z u) (L (y*(K x y)) z u)))
theorem e16927 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L x y z) (1:X))*(L (x*(K u x)) y z)) = (K u (L x y z)) :=
  (Eq.symm (e12526 (K u (L x y z)) (L (K u (L x y z)) (L x y z) (b (L (x*(K u x)) y z) (1:X))) ((b (L x y z) (1:X))*(L (x*(K u x)) y z)) (Eq.symm (e2377 u (L x y z) (b (L (x*(K u x)) y z) (1:X)))) (e16926 u x y z)))
theorem e16928 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (L x y z) (1:X))*(L (T x (b u x)) y z)) = (K u (L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (L x y z) (1:X))*(L j y z))) (Eq.symm (e12561 x u)))) (e16927 x y z u))
theorem e16929 [Identities X] [FlexibleAll X] (x y z u : X) : (K (L x y z) (b u x)) = (K u (L x y z)) :=
  (e12526 (K (L x y z) (b u x)) ((b (L x y z) (1:X))*(L (T x (b u x)) y z)) (K u (L x y z)) (Eq.symm (e16924 x y z (b u x))) (e16928 x y z u))
theorem e16930 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b y x) z u)) = (K y (L x z u)) :=
  (e14198 x z u (b y x) (K y (L x z u)) (e16929 x z u y))
theorem e16931 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L (b y x) z u)) = ((K y (L x z u))*x) :=
  (Eq.trans (e2563 x (L (b y x) z u)) (congrArg (fun j : X => (j*x)) (e16930 x y z u)))
theorem e16932 [Identities X] [FlexibleAll X] (x y z u w : X) : (K (b x (1:X)) (L y z u)) = w → (K y (L x z u)) = w :=
  fun h1 => (e14198 y z u x w (Eq.trans (Eq.symm (e12488 x (L y z u))) h1))
theorem e16933 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L (b y (1:X)) z u)) = w → (K y (L x z u)) = w :=
  fun h1 => (e12815 (L x z u) y w (Eq.trans (e7216 x z u (b y (1:X))) h1))
theorem e16934 [Identities X] [FlexibleAll X] (x y z u : X) : (K (L (b x (1:X)) y z) (b (s x u) (1:X))) = (K (b u (1:X)) (L (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (L (b x (1:X)) y z) j)) (e13112 u x))) (e16929 (b x (1:X)) y z (b u (1:X))))
theorem e16935 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (1:X)) (L (b y (1:X)) z u)) = (K (s y x) (L (b y (1:X)) z u)) :=
  (Eq.symm (e12815 (L (b y (1:X)) z u) (s y x) (K (b x (1:X)) (L (b y (1:X)) z u)) (e16934 y z u x)))
theorem e16936 [Identities X] [FlexibleAll X] (x y z u : X) : (K (s x y) (L (b x (1:X)) z u)) = (K (b x (1:X)) (L y z u)) :=
  (Eq.symm (e16932 y (b x (1:X)) z u (K (s x y) (L (b x (1:X)) z u)) (e16935 y x z u)))
theorem e16937 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (1:X)) (L y z u)) = (K x (L (s x y) z u)) :=
  (Eq.symm (e16933 (s x y) x z u (K (b x (1:X)) (L y z u)) (e16936 x y z u)))
theorem e16938 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (s x y) z u)) = (K y (L x z u)) :=
  (Eq.symm (e16932 x y z u (K x (L (s x y) z u)) (e16937 x y z u)))
theorem e16939 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x y) (L y z u)) = (K y (L x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K y (L j z u))) (e165 y x))) (e16938 y (b x y) z u)))
theorem e16940 [Identities X] [FlexibleAll X] (x y z u w : X) : (s (x*(K (L (b y z) u w) z)) z) = (s x ((K y (L z u w))*z)) :=
  (Eq.trans (e5191 x (L (b y z) u w) z) (congrArg (fun j : X => (s x j)) (e16931 z y u w)))
theorem e16941 [Identities X] [FlexibleAll X] (x y z u w : X) : (s (x*(K (b y z) (L z u w))) z) = (s x ((K y (L z u w))*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) z)) (e7216 (b y z) u w z))) (e16940 x y z u w))
theorem e16942 [Identities X] [FlexibleAll X] (x y z u w : X) : (s (x*(K y (L z u w))) y) = (s x ((K z (L y u w))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) y)) (e16939 z y u w))) (e16941 x z y u w))
theorem e16943 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x ((K y (L z u w))*z)) = ((s x z)*(K z (L y u w))) :=
  (Eq.symm (e12526 ((s x z)*(K z (L y u w))) (s (x*(K z (L y u w))) z) (s x ((K y (L z u w))*z)) (Eq.symm (e8853 x z (L y u w))) (e16942 x z y u w)))
theorem e16944 [Identities X] [FlexibleAll X] (x y z u w : X) : (s x (T y (L (b z y) u w))) = ((s x y)*(K y (L z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e16931 y z u w)))) (e16943 x z y u w))
theorem e16945 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (L (b y (1:X)) z u)) = (K y (L x z u)) :=
  (Eq.symm (e12815 (L x z u) y (K x (L (b y (1:X)) z u)) (e7216 x z u (b y (1:X)))))
theorem e16946 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(K y (L x z u))) = w → (T x (L (b y (1:X)) z u)) = w :=
  fun h1 => (e12992 x (L (b y (1:X)) z u) w (Eq.trans (congrArg (fun j : X => (x*j)) (e16945 x y z u)) h1))
theorem e16947 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L (b y x) z u)) = (x*(K y (L x z u))) :=
  (Eq.trans (e2349 x (L (b y x) z u)) (congrArg (fun j : X => (x*j)) (e16930 x y z u)))
theorem e16948 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L (b y (1:X)) z u)) = (T x (L (b y x) z u)) :=
  (e16946 x y z u (T x (L (b y x) z u)) (Eq.symm (e16947 x y z u)))
theorem e16949 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (s x (T y (L (b z y) u w))) x) = (T y (L (b z (1:X)) u w)) :=
  (e12439 (b (s x (T y (L (b z y) u w))) x) (T y (L (b z y) u w)) (T y (L (b z (1:X)) u w)) (e97 x (T y (L (b z y) u w))) (e16948 y z u w))
theorem e16950 [Identities X] [FlexibleAll X] (x y z u w : X) : (b ((s x y)*(K y (L z u w))) x) = (T y (L (b z (1:X)) u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e16944 x y z u w))) (e16949 x y z u w))
theorem e16951 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L (b y (1:X)) z u)) = (T x (b (L y z u) (1:X))) :=
  (Eq.symm (e12526 (T x (b (L y z u) (1:X))) (b ((s (1:X) x)*(K x (L y z u))) (1:X)) (T x (L (b y (1:X)) z u)) (Eq.symm (e16919 (1:X) x (L y z u))) (e16950 (1:X) x y z u)))
theorem e16952 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (b (L z y x) (1:X))) = (T (x*y) (b z (1:X))) :=
  (Eq.symm (e12526 (T (x*y) (b z (1:X))) (T (x*y) (L (b z (1:X)) y x)) (T (x*y) (b (L z y x) (1:X))) (Eq.symm (e12630 x y (b z (1:X)))) (e16951 (x*y) z y x)))
theorem e16953 [Identities X] [FlexibleAll X] (x y z : X) : (b (L x y z) (T (z*y) (b x (1:X)))) = (s (z*y) (L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y z) j)) (e16952 z y x))) (e13863 (L x y z) (z*y)))
theorem e16954 [Identities X] [FlexibleAll X] (x y z : X) : (T (b (L x y z) (z*y)) (b x (1:X))) = (s (z*y) (L x y z)) :=
  (e12526 (T (b (L x y z) (z*y)) (b x (1:X))) (b (L x y z) (T (z*y) (b x (1:X)))) (s (z*y) (L x y z)) (e16916 x y z (z*y)) (e16953 x y z))
theorem e16955 [Identities X] [FlexibleAll X] (x y z : X) : ((s (x*y) (L z y x))*z) = (z*(b (L z y x) (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e16954 z y x))) (e13243 (b (L z y x) (x*y)) z))
theorem e16956 [Identities X] [FlexibleAll X] (x y z : X) : ((s (x*y) (L z y x))*z) = ((x*y)*(a x y z)) :=
  (Eq.symm (e12439 ((x*y)*(a x y z)) (z*(b (L z y x) (x*y))) ((s (x*y) (L z y x))*z) (Eq.symm (e16887 z y x)) (e16955 x y z)))
theorem e16957 [Identities X] (x y z u : X) : ((b (x*y) x)*(L (b (b (x*y) x) (1:X)) z u)) = (b (x*y) (x*(L y z u))) :=
  (Eq.trans (e220 (x*y) x z u) (congrArg (fun j : X => (b (x*y) (x*(L j z u)))) (e9 x y)))
theorem e16958 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (s x y))*(L (b (b (x*y) x) (1:X)) z u)) = (b (x*y) (x*(L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (b (x*y) x) (1:X)) z u))) (e12760 x y))) (e16957 x y z u))
theorem e16959 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u)) = (b (x*y) (x*(L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (s x y))*(L (b j (1:X)) z u))) (e12760 x y))) (e16958 x y z u))
theorem e16960 [Identities X] [FlexibleAll X] (x y z u : X) : (b x ((s x y)*(L (b (s x y) x) z u))) = (b (x*y) (x*(L y z u))) :=
  (e12526 (b x ((s x y)*(L (b (s x y) x) z u))) ((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u)) (b (x*y) (x*(L y z u))) (Eq.symm (e220 x (s x y) z u)) (e16959 x y z u))
theorem e16961 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) (x*(L y z u))) = (b x ((s x y)*(L y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((s x y)*(L j z u)))) (e97 x y))) (e16960 x y z u)))
theorem e16962 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (L x y z)) x u) = (b u ((s u x)*(L x y z))) :=
  (e12500 u x (L x y z) (b u ((s u x)*(L x y z))) (e16961 u x y z))
theorem e16963 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(L (b y (L y z u)) y x)) = ((s x y)*(L y z u)) :=
  (e12642 x ((s x y)*(L y z u)) (L (b y (L y z u)) y x) (Eq.symm (e16962 y z u x)))
theorem e16964 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x y)*z) (b x (y*z))) = u → (a x (b x y) z) = u :=
  fun h1 => (e12442 ((b x y)*z) (a x (b x y) z) u (Eq.trans (congrArg (fun j : X => (b ((b x y)*z) j)) (e13476 x y z)) h1))
theorem e16965 [FlexibleAll X] (x y z : X) : ((x*y)*(b x (z*(b x (x*y))))) = (((x*y)*(b x z))*y) :=
  (Eq.symm (e12649 ((x*y)*(b x z)) x y ((x*y)*(b x (z*(b x (x*y))))) (e12431 (x*y) x z)))
theorem e16966 [FlexibleAll X] (x y z : X) : (((x*y)*(b x z))*y) = ((x*y)*(b x (z*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(b x (z*j)))) (e9 x y))) (e16965 x y z)))
theorem e16967 [Identities X] [FlexibleAll X] (x y z : X) : (b ((b x y)*z) (b (x*z) ((x*z)*(b x (y*z))))) = (a (x*z) (b x y) z) :=
  (Eq.symm (Eq.trans (e13206 (x*z) (b x y) z) (congrArg (fun j : X => (b ((b x y)*z) (b (x*z) j))) (e16966 x z y))))
theorem e16968 [Identities X] [FlexibleAll X] (x y z : X) : (b ((b x y)*z) (b x (y*z))) = (a (x*z) (b x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((b x y)*z) j)) (e9 (x*z) (b x (y*z))))) (e16967 x y z))
theorem e16969 [Identities X] [FlexibleAll X] (x y z : X) : (a (x*y) (b x z) y) = (a x (b x z) y) :=
  (Eq.symm (e16964 x z y (a (x*y) (b x z) y) (e16968 x z y)))
theorem e16970 [Identities X] [FlexibleAll X] (x y z : X) : (a (x*y) z y) = (a x (b x (x*z)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (x*y) j y)) (e9 x z))) (e16969 x y (x*z)))
theorem e16971 [Identities X] [FlexibleAll X] (x y z : X) : (a (x*y) z y) = (a x z y) :=
  (Eq.trans (e16970 x y z) (congrArg (fun j : X => (a x j y)) (e9 x z)))
theorem e16972 [Identities X] (x y z u w v5 : X) : (R (L x y z) u w) = (L v5 y z) → (R x u w) = v5 :=
  fun h1 => (e12492 (R x u w) y z v5 (Eq.trans (Eq.symm (e168 x y z u w)) h1))
theorem e16973 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y (L x z u)) = x :=
  (e16972 x z u y (L x z u) x (e12637 (L x z u) y))
theorem e16974 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*(L x y z)) = (b x (L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L x y z))) (e16973 x (b x (1:X)) y z))) (e414 x (L x y z))))
theorem e16975 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L x y z) u (b x (1:X))) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e12707 x u))) (e190 x u (b x (1:X)) y z)))
theorem e16976 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y z) = u → (L (L x y z) w (b x (1:X))) = u :=
  fun h1 => (e12851 (L x y z) w (b x (1:X)) u (Eq.trans (e16975 x y z (T w (b x (1:X)))) h1))
theorem e16977 [Identities X] [FlexibleAll X] (x y z : X) : (L (L (b x y) x (b y (1:X))) z (b (b x y) (1:X))) = ((b x (1:X))*y) :=
  (e16976 (b x y) x (b y (1:X)) ((b x (1:X))*y) z (e16922 x y))
theorem e16978 [Identities X] [FlexibleAll X] (x y z : X) : (L ((b x (1:X))*y) z (b (b x y) (1:X))) = ((b x (1:X))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z (b (b x y) (1:X)))) (e16922 x y))) (e16977 x y z))
theorem e16979 [Identities X] [FlexibleAll X] (x y z : X) : (b x (L y x (b x (1:X)))) = z → ((b x (1:X))*y) = z :=
  fun h1 => (e14421 x y z (Eq.trans (congrArg (fun j : X => (b x j)) (e16716 y x)) h1))
theorem e16980 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x y) ((b x (1:X))*y)) = z → ((b (b x y) (1:X))*((b x (1:X))*y)) = z :=
  fun h1 => (e16979 (b x y) ((b x (1:X))*y) z (Eq.trans (congrArg (fun j : X => (b (b x y) j)) (e16978 x y (b x y))) h1))
theorem e16981 [Identities X] [FlexibleAll X] (x y : X) : (b (x*(1:X)) (L x y (b y (1:X)))) = (a x y (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(1:X)) j)) (e12698 x y))) (e4812 x (1:X) y))
theorem e16982 [Identities X] [FlexibleAll X] (x y : X) : (b x (L x y (b y (1:X)))) = (a x y (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L x y (b y (1:X))))) (e11 x))) (e16981 x y))
theorem e16983 [Identities X] [FlexibleAll X] (x y z : X) : (L x (b y z) z) = (b z y) → (b (b y z) (1:X)) = x :=
  fun h1 => (e12492 (b (b y z) (1:X)) (b y z) z x (Eq.trans (e12729 y z) (Eq.symm h1)))
theorem e16984 [Identities X] (x y z u w v5 : X) : ((x*y)*(L (L z y x) u w)) = v5 → (x*(y*(L z u w))) = v5 :=
  fun h1 => (e13194 x y (L z u w) v5 (Eq.trans (congrArg (fun j : X => ((x*y)*j)) (e190 z u w y x)) h1))
theorem e16985 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : ((x*y)*(L (L x z u) w v5)) = v6 → (x*(y*(L (L x z u) w v5))) = v6 :=
  fun h1 => (e16984 x y (L x z u) w v5 v6 (Eq.trans (congrArg (fun j : X => ((x*y)*(L j w v5))) (e12871 x z u y)) h1))
theorem e16986 [Identities X] [FlexibleAll X] (x y : X) : ((x*y)*(b x (1:X))) = (x*(y*(b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e12708 x y))) (e37 x y (b x (1:X))))
theorem e16987 [Identities X] [FlexibleAll X] (x y : X) : (T (b (b x (1:X)) (b x y)) (b x (1:X))) = (b (b x (1:X)) (s y x)) :=
  (Eq.trans (e12747 (b x (1:X)) (b x y)) (congrArg (fun j : X => (b (b x (1:X)) j)) (e12803 x y)))
theorem e16988 [Identities X] [FlexibleAll X] (x y : X) : (T (b x (b (b x (1:X)) y)) (b x (1:X))) = (b (b x (1:X)) (s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b x (1:X)))) (e12783 x y))) (e16987 x y))
theorem e16989 [Identities X] [FlexibleAll X] (x y : X) : (s (s x y) (b y (1:X))) = (b y (b (b y (1:X)) x)) :=
  (e13441 (b y (b (b y (1:X)) x)) (b y (1:X)) (s x y) (e16988 y x))
theorem e16990 [Identities X] [FlexibleAll X] (x y : X) : (s (x*(b y (1:X))) y) = ((s x y)*(b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e12697 x y))) (e13364 (s x y) y))
theorem e16991 [Identities X] [FlexibleAll X] (x y : X) : (b ((s x y)*(b y (1:X))) (s (x*((b y (1:X))*y)) y)) = (L y (b y (1:X)) x) :=
  (Eq.symm (Eq.trans (e8406 y (b y (1:X)) x) (congrArg (fun j : X => (b j (s (x*((b y (1:X))*y)) y))) (e16990 x y))))
theorem e16992 [Identities X] [FlexibleAll X] (x y : X) : (b ((s x y)*(b y (1:X))) (s (x*(1:X)) y)) = (L y (b y (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s x y)*(b y (1:X))) (s (x*j) y))) (e12436 y))) (e16991 x y))
theorem e16993 [Identities X] [FlexibleAll X] (x y : X) : (b ((s x y)*(b y (1:X))) (s x y)) = (L y (b y (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s x y)*(b y (1:X))) (s j y))) (e11 x))) (e16992 x y))
theorem e16994 [Identities X] [FlexibleAll X] (x y : X) : (b (s x y) (s (s x y) (b y (1:X)))) = (L y (b y (1:X)) x) :=
  (Eq.symm (e12526 (L y (b y (1:X)) x) (b ((s x y)*(b y (1:X))) (s x y)) (b (s x y) (s (s x y) (b y (1:X)))) (Eq.symm (e16993 x y)) (e12760 (s x y) (b y (1:X)))))
theorem e16995 [Identities X] [FlexibleAll X] (x y : X) : (b (s x y) (b y (b (b y (1:X)) x))) = (L y (b y (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) j)) (e16989 x y))) (e16994 x y))
theorem e16996 [Identities X] [FlexibleAll X] (x y : X) : (L x (b x (1:X)) y) = (b y (s y (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (1:X)) y)) (e12437 x))) (e12728 (b x (1:X)) y))
theorem e16997 [Identities X] [FlexibleAll X] (x y : X) : (b (s x y) (b y (b (b y (1:X)) x))) = (b (b y x) (s (b y x) (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) j)) (e16989 x y))) (e15666 x y (b y (1:X))))
theorem e16998 [Identities X] [FlexibleAll X] (x y : X) : (b (s x y) (b y (b (b y (1:X)) x))) = (L y (b y (1:X)) (b y x)) :=
  (Eq.symm (e12439 (L y (b y (1:X)) (b y x)) (b (b y x) (s (b y x) (b y (1:X)))) (b (s x y) (b y (b (b y (1:X)) x))) (e16996 y (b y x)) (e16997 x y)))
theorem e16999 [Identities X] [FlexibleAll X] (x y : X) : (L x (b x (1:X)) (b x y)) = (L x (b x (1:X)) y) :=
  (Eq.symm (e12526 (L x (b x (1:X)) y) (b (s y x) (b x (b (b x (1:X)) y))) (L x (b x (1:X)) (b x y)) (Eq.symm (e16995 y x)) (e16998 y x)))
theorem e17000 [Identities X] [FlexibleAll X] (x y : X) : (L x (b x (1:X)) (x*y)) = (L x (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b x (1:X)) j)) (e9 x y))) (e16999 x (x*y))))
theorem e17001 [Identities X] [FlexibleAll X] (x y z u : X) : (((x*y)*(b x (1:X)))*(L (L x (b x (1:X)) y) z u)) = ((x*y)*((b x (1:X))*(L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((x*y)*(b x (1:X)))*(L j z u))) (e17000 x y))) (e213 (x*y) (b x (1:X)) x z u))
theorem e17002 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(y*(b x (1:X))))*(L (L x (b x (1:X)) y) z u)) = ((x*y)*((b x (1:X))*(L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (L x (b x (1:X)) y) z u))) (e16986 x y))) (e17001 x y z u))
theorem e17003 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(y*(b x (1:X))))*(L (L x (b x (1:X)) y) z u)) = ((x*y)*(b x (L x z u))) :=
  (Eq.trans (e17002 x y z u) (congrArg (fun j : X => ((x*y)*j)) (e16974 x z u)))
theorem e17004 [Identities X] [FlexibleAll X] (x y z u : X) : (x*((y*(b x (1:X)))*(L (L x (b x (1:X)) y) z u))) = ((x*y)*(b x (L x z u))) :=
  (e16985 x (y*(b x (1:X))) (b x (1:X)) y z u ((x*y)*(b x (L x z u))) (e17003 x y z u))
theorem e17005 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(y*((b x (1:X))*(L x z u)))) = ((x*y)*(b x (L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e213 y (b x (1:X)) x z u))) (e17004 x y z u))
theorem e17006 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(b x (L x z u))) = (x*(y*(b x (L x z u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(y*j))) (e16974 x z u))) (e17005 x y z u)))
theorem e17007 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (L x y z)) u x) = (b x (L x y z)) :=
  (e230 x u (b x (L x y z)) (b x (L x y z)) (e17006 x u y z))
theorem e17008 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (L x y z) x) (1:X)) = (b x (L x y z)) :=
  (e16983 (b x (L x y z)) (L x y z) x (e17007 x y z (b (L x y z) x)))
theorem e17009 [Identities X] [FlexibleAll X] (x y : X) : (b (a x (b x (1:X)) y) (1:X)) = (b y (L y x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e12734 y x))) (e17008 y x (b x (1:X))))
theorem e17010 [Identities X] [FlexibleAll X] (x y : X) : (b (a x (b x (1:X)) y) (1:X)) = (a y x (b x (1:X))) :=
  (Eq.symm (e12439 (a y x (b x (1:X))) (b y (L y x (b x (1:X)))) (b (a x (b x (1:X)) y) (1:X)) (Eq.symm (e16982 y x)) (e17009 x y)))
theorem e17011 [Identities X] [FlexibleAll X] (x y : X) : (b ((b x (1:X))*y) (b x y)) = (a x (b x (1:X)) y) :=
  (e12526 (b ((b x (1:X))*y) (b x y)) (b y (b x (b (b x (1:X)) y))) (a x (b x (1:X)) y) (e12787 x y) (e12793 y x))
theorem e17012 [Identities X] [FlexibleAll X] (x y : X) : (b (b x y) (L (b x y) x (b y (1:X)))) = (b (b ((b x (1:X))*y) (b x y)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j (b x y)) (1:X))) (e16922 x y))) (e17008 (b x y) x (b y (1:X)))))
theorem e17013 [Identities X] [FlexibleAll X] (x y : X) : (b (b ((b x (1:X))*y) (b x y)) (1:X)) = (b (b x y) ((b x (1:X))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) j)) (e16922 x y))) (e17012 x y)))
theorem e17014 [Identities X] [FlexibleAll X] (x y : X) : (b (b x y) ((b x (1:X))*y)) = (b (a x (b x (1:X)) y) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17011 x y))) (e17013 x y)))
theorem e17015 [Identities X] [FlexibleAll X] (x y : X) : (b (b x y) ((b x (1:X))*y)) = (a y x (b x (1:X))) :=
  (Eq.symm (e12439 (a y x (b x (1:X))) (b (a x (b x (1:X)) y) (1:X)) (b (b x y) ((b x (1:X))*y)) (Eq.symm (e17010 x y)) (e17014 x y)))
theorem e17016 [Identities X] [FlexibleAll X] (x y : X) : ((b (b x y) (1:X))*((b x (1:X))*y)) = (a y x (b x (1:X))) :=
  (e16980 x y (a y x (b x (1:X))) (e17015 x y))
theorem e17017 [Identities X] [FlexibleAll X] (x y : X) : (a (x*y) x (b x (1:X))) = ((b y (1:X))*((b x (1:X))*(x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b j (1:X))*((b x (1:X))*(x*y)))) (e9 x y))) (e17016 x (x*y))))
theorem e17018 [Identities X] [FlexibleAll X] (x y : X) : (a (x*y) x (b x (1:X))) = ((b y (1:X))*(L y x (b x (1:X)))) :=
  (Eq.trans (e17017 x y) (congrArg (fun j : X => ((b y (1:X))*j)) (e12529 x y)))
theorem e17019 [Identities X] [FlexibleAll X] (x y : X) : (a (x*y) x (b x (1:X))) = (b y (L y x (b x (1:X)))) :=
  (Eq.symm (e12439 (b y (L y x (b x (1:X)))) ((b y (1:X))*(L y x (b x (1:X)))) (a (x*y) x (b x (1:X))) (Eq.symm (e16974 y x (b x (1:X)))) (e17018 x y)))
theorem e17020 [Identities X] [FlexibleAll X] (x y : X) : (x*(a x y (b y (1:X)))) = (L x y (b y (1:X))) :=
  (e12642 x (L x y (b y (1:X))) (a x y (b y (1:X))) (e16982 x y))
theorem e17021 [Identities X] [FlexibleAll X] (x y z : X) : (b x (L x y (b y (1:X)))) = z → (a x y (b y (1:X))) = z :=
  fun h1 => (e12442 x (a x y (b y (1:X))) z (Eq.trans (congrArg (fun j : X => (b x j)) (e17020 x y)) h1))
theorem e17022 [Identities X] [FlexibleAll X] (x y z : X) : (a (x*y) x (b x (1:X))) = z → (a y x (b x (1:X))) = z :=
  fun h1 => (e17021 y x z (Eq.trans (Eq.symm (e17019 x y)) h1))
theorem e17023 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (b y ((y*z)*(b z x)))) = u → (a y z (b z x)) = u :=
  fun h1 => (e14855 z (b z x) y u (Eq.trans (congrArg (fun j : X => (b j (b y ((y*z)*(b z x))))) (e3 z x)) h1))
theorem e17024 [FlexibleAll X] (x y z : X) : (b x ((y*x)*(b y (z*x)))) = (T ((y*x)*(b y z)) x) :=
  (Eq.symm (Eq.trans (e13 ((y*x)*(b y z)) x) (congrArg (fun j : X => (b x j)) (e16966 y x z))))
theorem e17025 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(T ((y*x)*(b y z)) x)) = (b x ((x*y)*(b y (z*x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e17024 x y z))) (e16768 x y (b y (z*x))))
theorem e17026 [Identities X] [FlexibleAll X] (x y z : X) : (T ((K x y)*((y*x)*(b y z))) x) = (b x ((x*y)*(b y (z*x)))) :=
  (Eq.symm (e12439 (b x ((x*y)*(b y (z*x)))) ((K x y)*(T ((y*x)*(b y z)) x)) (T ((K x y)*((y*x)*(b y z))) x) (Eq.symm (e17025 x y z)) (e2887 x y ((y*x)*(b y z)))))
theorem e17027 [Identities X] [FlexibleAll X] (x y z : X) : (b x ((x*y)*(b y (z*x)))) = (T ((x*y)*(b y z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e12831 x y (b y z)))) (e17026 x y z)))
theorem e17028 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (T ((y*z)*(b z x)) y)) = (a y z (b z x)) :=
  (Eq.symm (Eq.trans (e13275 y z (b z x)) (congrArg (fun j : X => (b (j*y) (T ((y*z)*(b z x)) y))) (e3 z x))))
theorem e17029 [Identities X] [FlexibleAll X] (x y z : X) : (b x (T ((y*z)*(b z (s x y))) y)) = (a y z (b z (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T ((y*z)*(b z (s x y))) y))) (e17 x y))) (e17028 (s x y) y z))
theorem e17030 [Identities X] [FlexibleAll X] (x y z : X) : (b x (b y ((y*z)*(b z ((s x y)*y))))) = (a y z (b z (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e17027 y z (s x y))))) (e17029 x y z))
theorem e17031 [Identities X] [FlexibleAll X] (x y z : X) : (b x (b y ((y*z)*(b z x)))) = (a y z (b z (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (b y ((y*z)*(b z j))))) (e17 x y))) (e17030 x y z))
theorem e17032 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b y (s z x))) = (a x y (b y z)) :=
  (Eq.symm (e17023 z x y (a x y (b y (s z x))) (e17031 z x y)))
theorem e17033 [Identities X] [FlexibleAll X] (x y : X) : (a x y (b y (1:X))) = (a x y (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (b y j))) (e299 x))) (e17032 x y x))
theorem e17034 [Identities X] [FlexibleAll X] (x y : X) : (a (x*y) x (b x (x*y))) = (a y x (b x (1:X))) :=
  (Eq.symm (e17022 x y (a (x*y) x (b x (x*y))) (e17033 (x*y) x)))
theorem e17035 [Identities X] [FlexibleAll X] (x y : X) : (a (x*y) x y) = (a y x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (x*y) x j)) (e9 x y))) (e17034 x y))
theorem e17036 [Identities X] [FlexibleAll X] (x y : X) : (a x y (b y (1:X))) = (a y y x) :=
  (Eq.symm (e12526 (a y y x) (a (y*x) y x) (a x y (b y (1:X))) (Eq.symm (e16971 y x y)) (e17035 y x)))
theorem e17037 (x y z u : X) : (b (x*((b x y)*z)) (y*z)) = u → (a x (b x y) z) = u :=
  fun h1 => (e13324 x (b x y) z u (Eq.trans (congrArg (fun j : X => (b (x*((b x y)*z)) (j*z))) (e3 x y)) h1))
theorem e17038 [Identities X] [FlexibleAll X] (x y z : X) : (b (L x y (b y (1:X))) ((1:X)*x)) = z → (a y (b y (1:X)) x) = z :=
  fun h1 => (e17037 y (1:X) x z (Eq.trans (congrArg (fun j : X => (b j ((1:X)*x))) (e12732 y x)) h1))
theorem e17039 [Identities X] [FlexibleAll X] (x y z : X) : (b (L x y (b y (1:X))) x) = z → (a y (b y (1:X)) x) = z :=
  fun h1 => (e17038 x y z (Eq.trans (congrArg (fun j : X => (b (L x y (b y (1:X))) j)) (e8 x)) h1))
theorem e17040 [Identities X] [FlexibleAll X] (x y : X) : (b (s (b x (1:X)) y) (1:X)) = (b (b y (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b y (1:X)) j)) (e12437 x))) (e13112 y (b x (1:X)))))
theorem e17041 [Identities X] [FlexibleAll X] (x y : X) : (b (b (b x (1:X)) y) (1:X)) = (s (b y (1:X)) x) :=
  (e12731 (s (b y (1:X)) x) (b (b x (1:X)) y) (e17040 y x))
theorem e17042 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x (1:X)) (y*(b z (1:X)))) = (b (b (z*(b y (1:X))) x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j x) (1:X))) (e13110 y z))) (e17041 (y*(b z (1:X))) x)))
theorem e17043 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (1:X)) y (b y (1:X))) = (y*(b (x*y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e13109 y x))) (e12732 y (b x (1:X)))))
theorem e17044 [Identities X] [FlexibleAll X] (x y : X) : (b (L (b x (1:X)) y (b y (1:X))) (b x (1:X))) = (s (b x (1:X)) (y*(b (x*y) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b x (1:X)) j)) (e17043 x y))) (e5824 (b x (1:X)) y (b y (1:X)))))
theorem e17045 [Identities X] [FlexibleAll X] (x y : X) : (b (L (b x (1:X)) y (b y (1:X))) (b x (1:X))) = (b (b ((x*y)*(b y (1:X))) x) (1:X)) :=
  (Eq.symm (e12439 (b (b ((x*y)*(b y (1:X))) x) (1:X)) (s (b x (1:X)) (y*(b (x*y) (1:X)))) (b (L (b x (1:X)) y (b y (1:X))) (b x (1:X))) (Eq.symm (e17042 x y (x*y))) (e17044 x y)))
theorem e17046 [Identities X] [FlexibleAll X] (x y : X) : (b (L (b x (1:X)) y (b y (1:X))) (b x (1:X))) = (b (b (L x y (b y (1:X))) x) (1:X)) :=
  (Eq.trans (e17045 x y) (congrArg (fun j : X => (b (b j x) (1:X))) (e12698 x y)))
theorem e17047 [Identities X] [FlexibleAll X] (x y : X) : (b (L (b x (1:X)) y (b y (1:X))) (b x (1:X))) = (b (a y (b y (1:X)) x) (1:X)) :=
  (Eq.trans (e17046 x y) (congrArg (fun j : X => (b j (1:X))) (e12734 x y)))
theorem e17048 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (1:X)) (b y (1:X))) = (b (a x (b x (1:X)) y) (1:X)) :=
  (e17039 (b y (1:X)) x (b (a x (b x (1:X)) y) (1:X)) (e17047 y x))
theorem e17049 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x (b x (1:X)) y) (1:X)) = z → (a y x (b x (1:X))) = z :=
  fun h1 => (e17021 y x z (Eq.trans (Eq.symm (e17009 x y)) h1))
theorem e17050 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (b y (1:X))) = z → (a y x (b x (1:X))) = z :=
  fun h1 => (e17049 x y z (Eq.trans (Eq.symm (e17048 x y)) h1))
theorem e17051 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (1:X)) (T (b y (1:X)) z)) = u → (a (T y z) x (b x (1:X))) = u :=
  fun h1 => (e17050 x (T y z) u (Eq.trans (congrArg (fun j : X => (a x (b x (1:X)) j)) (Eq.symm (e13229 y z))) h1))
theorem e17052 [Identities X] [FlexibleAll X] (x y : X) : (b (L (T x y) y (b y (1:X))) (T x y)) = (s (T x y) ((b y (1:X))*(x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) j)) (e12692 x y))) (e5824 (T x y) y (b y (1:X)))))
theorem e17053 [Identities X] [FlexibleAll X] (x y : X) : (s (T x y) ((b y (1:X))*(x*y))) = (b ((b y (1:X))*(x*y)) (T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T x y))) (e12692 x y))) (e17052 x y)))
theorem e17054 [Identities X] [FlexibleAll X] (x y z : X) : (s (T x y) (z*(x*y))) = (s x (z*(y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e3019 z x y))) (e13505 x (z*(x*y)) y)))
theorem e17055 [Identities X] [FlexibleAll X] (x y : X) : (b ((b x (1:X))*(y*x)) (T y x)) = (s y ((b x (1:X))*(x*y))) :=
  (e12526 (b ((b x (1:X))*(y*x)) (T y x)) (s (T y x) ((b x (1:X))*(y*x))) (s y ((b x (1:X))*(x*y))) (Eq.symm (e17053 y x)) (e17054 y x (b x (1:X))))
theorem e17056 [Identities X] [FlexibleAll X] (x y : X) : (b ((b x (1:X))*(y*x)) (T y x)) = (s y (L y x (b x (1:X)))) :=
  (Eq.trans (e17055 x y) (congrArg (fun j : X => (s y j)) (e12529 x y)))
theorem e17057 [Identities X] [FlexibleAll X] (x y : X) : (b ((b x (1:X))*(y*x)) (T y x)) = (b (L y x (b x (1:X))) y) :=
  (Eq.symm (e12439 (b (L y x (b x (1:X))) y) (s y (L y x (b x (1:X)))) (b ((b x (1:X))*(y*x)) (T y x)) (Eq.symm (e5824 y x (b x (1:X)))) (e17056 x y)))
theorem e17058 [Identities X] [FlexibleAll X] (x y : X) : (b ((b x (1:X))*(y*x)) (T y x)) = (a x (b x (1:X)) y) :=
  (Eq.symm (e12439 (a x (b x (1:X)) y) (b (L y x (b x (1:X))) y) (b ((b x (1:X))*(y*x)) (T y x)) (Eq.symm (e12734 y x)) (e17057 x y)))
theorem e17059 [Identities X] [FlexibleAll X] (x y z : X) : (b (T ((b x (1:X))*(y*x)) z) (T (T y z) x)) = (a x (b x (1:X)) (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T (T y z) x))) (Eq.symm (e16893 x y z)))) (e17058 x (T y z)))
theorem e17060 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b y (b z y))) = (K z (T x y)) :=
  (e14032 (b z y) y x (K z (T x y)) (e6497 z y x))
theorem e17061 [Identities X] (x y z u : X) : (b x ((K y x)*z)) = u → (b (T x y) z) = u :=
  fun h1 => (e12442 x (b (T x y) z) u (Eq.trans (congrArg (fun j : X => (b x j)) (e2523 x y z)) h1))
theorem e17062 [Identities X] (x y z u : X) : (b x y) = z → (b (T x u) ((K x u)*y)) = z :=
  fun h1 => (e17061 x u ((K x u)*y) z (Eq.trans (congrArg (fun j : X => (b x j)) (e2615 u x y)) h1))
theorem e17063 [Identities X] [FlexibleAll X] (x y z : X) : (b (T ((b x (1:X))*(y*x)) z) ((K ((b x (1:X))*(y*x)) z)*(T y x))) = (a x (b x (1:X)) y) :=
  (e17062 ((b x (1:X))*(y*x)) (T y x) (a x (b x (1:X)) y) z (e17058 x y))
theorem e17064 [Identities X] [FlexibleAll X] (x y z : X) : (b (T ((b x (1:X))*(y*x)) z) ((K z (b (y*x) x))*(T y x))) = (a x (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T ((b x (1:X))*(y*x)) z) (j*(T y x)))) (e12533 x (y*x) z))) (e17063 x y z))
theorem e17065 [Identities X] [FlexibleAll X] (x y z : X) : (b (T ((b x (1:X))*(y*x)) z) ((K z (b x (b y x)))*(T y x))) = (a x (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T ((b x (1:X))*(y*x)) z) ((K z j)*(T y x)))) (e12765 y x))) (e17064 x y z))
theorem e17066 [Identities X] [FlexibleAll X] (x y z : X) : (b (T ((b x (1:X))*(y*x)) z) ((K y (T z x))*(T y x))) = (a x (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T ((b x (1:X))*(y*x)) z) (j*(T y x)))) (e17060 z x y))) (e17065 x y z))
theorem e17067 [Identities X] [FlexibleAll X] (x y z : X) : (b (T ((b x (1:X))*(y*x)) z) (T (T y z) x)) = (a x (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T ((b x (1:X))*(y*x)) z) j)) (e9219 y z x))) (e17066 x y z))
theorem e17068 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (T y z)) = (a x (b x (1:X)) y) :=
  (e12526 (a x (b x (1:X)) (T y z)) (b (T ((b x (1:X))*(y*x)) z) (T (T y z) x)) (a x (b x (1:X)) y) (Eq.symm (e17059 x y z)) (e17067 x y z))
theorem e17069 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x y) z (b z (1:X))) = (a z (b z (1:X)) (b x (1:X))) :=
  (e17051 z x y (a z (b z (1:X)) (b x (1:X))) (e17068 z (b x (1:X)) y))
theorem e17070 [Identities X] [FlexibleAll X] (x y z u : X) : (a (T x y) z (b z (1:X))) = u → (a x z (b z (1:X))) = u :=
  fun h1 => (e17050 z x u (Eq.trans (Eq.symm (e17069 x y z)) h1))
theorem e17071 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b y (1:X))) = (a y y (T x z)) :=
  (e17070 x z y (a y y (T x z)) (e17036 (T x z) y))
theorem e17072 [Identities X] [FlexibleAll X] (x y z : X) : (a x x (T y z)) = (a x x y) :=
  (Eq.symm (e12526 (a x x y) (a y x (b x (1:X))) (a x x (T y z)) (Eq.symm (e17036 y x)) (e17071 y x z)))
theorem e17073 (x y z u : X) : ((x*(T y x))*z) = u → ((y*x)*z) = u :=
  fun h1 => (e12650 (y*x) (T y x) z u (Eq.trans (congrArg (fun j : X => ((j*(T y x))*z)) (e450 y x)) h1))
theorem e17074 [Identities X] [FlexibleAll X] (x y z : X) : ((x*y)*(K z y)) = (x*(T y (b z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e12562 y z))) (e2442 x y (b z y)))
theorem e17075 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(T y (b z y)))*z) = ((x*y)*(T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e17074 x y z))) (e2445 (x*y) z y))
theorem e17076 [Identities X] (x y z : X) : (((x*y)*(b (x*y) z))*(a (b (x*y) z) x y)) = ((R (s z (x*y)) x y)*(x*y)) :=
  (Eq.symm (e12439 ((R (s z (x*y)) x y)*(x*y)) ((x*y)*(R (b (x*y) z) x y)) (((x*y)*(b (x*y) z))*(a (b (x*y) z) x y)) (e546 z (x*y) x y) (e10908 x y (b (x*y) z))))
theorem e17077 [Identities X] (x y z u : X) : (((x*y)*(b (x*y) z))*(a (b (x*y) z) x y)) = u → (((s z (x*y))*x)*y) = u :=
  fun h1 => (e12681 (s z (x*y)) x y u (Eq.trans (Eq.symm (e17076 x y z)) h1))
theorem e17078 [Identities X] (x y z : X) : (((x*y)*(b (x*y) (x*z)))*(a (b (x*y) (x*z)) x y)) = (x*(y*(R (b y z) x y))) :=
  (Eq.symm (e12439 (x*(y*(R (b y z) x y))) ((x*y)*(R (b (x*y) (x*z)) x y)) (((x*y)*(b (x*y) (x*z)))*(a (b (x*y) (x*z)) x y)) (Eq.symm (e285 x y z x y)) (e10908 x y (b (x*y) (x*z)))))
theorem e17079 [Identities X] (x y z : X) : (((s (x*y) (x*z))*x)*z) = (x*(z*(R (b z y) x z))) :=
  (e17077 x z (x*y) (x*(z*(R (b z y) x z))) (e17078 x z y))
theorem e17080 [Identities X] (x y : X) : (x*(y*(R (b y (y*x)) x y))) = (((x*(K y x))*x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*x)*y)) (e4401 x y x))) (e17079 x (y*x) y)))
theorem e17081 [Identities X] [FlexibleAll X] (x y : X) : (x*(y*(R (b y (y*x)) x y))) = ((x*(T x (b y x)))*y) :=
  (Eq.trans (e17080 x y) (congrArg (fun j : X => (j*y)) (e12563 x y x)))
theorem e17082 [Identities X] [FlexibleAll X] (x y : X) : (x*(y*(R (b y (y*x)) x y))) = ((x*x)*(T y x)) :=
  (Eq.symm (e12439 ((x*x)*(T y x)) ((x*(T x (b y x)))*y) (x*(y*(R (b y (y*x)) x y))) (Eq.symm (e17075 x x y)) (e17081 x y)))
theorem e17083 [Identities X] [FlexibleAll X] (x y : X) : (x*(y*(R x x y))) = ((x*x)*(T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(y*(R j x y)))) (e9 y x))) (e17082 x y))
theorem e17084 [Identities X] [FlexibleAll X] (x y : X) : ((x*(T y x))*(a x x (T y x))) = (y*(R x x y)) :=
  (e12425 x ((x*(T y x))*(a x x (T y x))) ((x*x)*(T y x)) (y*(R x x y)) (e13156 x x (T y x)) (e17083 x y))
theorem e17085 [Identities X] [FlexibleAll X] (x y : X) : ((x*y)*(a y y (T x y))) = (x*(R y y x)) :=
  (e17073 y x (a y y (T x y)) (x*(R y y x)) (e17084 y x))
theorem e17086 [Identities X] [FlexibleAll X] (x y : X) : ((x*y)*(a y y x)) = (x*(R y y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e17072 y x y))) (e17085 x y))
theorem e17087 [Identities X] [FlexibleAll X] (x y z : X) : ((x*y)*(a y y x)) = (x*z) → (R y y x) = z :=
  fun h1 => (e24 x (R y y x) z (Eq.trans (Eq.symm (e17086 x y)) h1))
theorem e17088 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(a x y (K z u))) = w → (T x (a u y z)) = w :=
  fun h1 => (e13548 x u y z w (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e9066 x y z u))) h1))
theorem e17089 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (x*(a x y (K z (L u w v5)))) = (T x (a u y (L z w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(a x y j))) (e7216 z w v5 u))) (e15535 x y (L z w v5) u))
theorem e17090 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (a (L y z u) w v5)) = (T x (a y w (L v5 z u))) :=
  (e17088 x w v5 (L y z u) (T x (a y w (L v5 z u))) (e17089 x w v5 y z u))
theorem e17091 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (L z y x)) = (b (y*(L z y x)) (y*z)) :=
  (Eq.trans (e13206 x y (L z y x)) (congrArg (fun j : X => (b (y*(L z y x)) j)) (e2156 x y z)))
theorem e17092 [Identities X] [FlexibleAll X] (x y z : X) : (T x (b (b y z) (1:X))) = (x*(K x (b z y))) :=
  (Eq.trans (e12486 x (b y z)) (congrArg (fun j : X => (x*j)) (e12525 y z x)))
theorem e17093 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (b y z) (1:X))) = u → (T x (b z y)) = u :=
  fun h1 => (e12992 x (b z y) u (Eq.trans (Eq.symm (e17092 x y z)) h1))
theorem e17094 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (a y z (L u z y)) (1:X))) = w → (T x (b (z*u) (z*(L u z y)))) = w :=
  fun h1 => (e17093 x (z*(L u z y)) (z*u) w (Eq.trans (congrArg (fun j : X => (T x (b j (1:X)))) (Eq.symm (e17091 y z u))) h1))
theorem e17095 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (a (L y z u) z u)) = (T x (b (z*y) (z*(L y z u)))) :=
  (Eq.symm (e17094 x u z y (T x (a (L y z u) z u)) (e16665 x u z (L y z u))))
theorem e17096 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (a y z (L u z u))) = (T x (b (z*y) (z*(L y z u)))) :=
  (e12526 (T x (a y z (L u z u))) (T x (a (L y z u) z u)) (T x (b (z*y) (z*(L y z u)))) (Eq.symm (e17090 x y z u z u)) (e17095 x y z u))
theorem e17097 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (y*z) (y*(L z y u)))) = (T x (a z y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (a z y j))) (e12457 u y))) (e17096 x z y u)))
theorem e17098 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L y z (b u (1:X)))) = (x*(K x (L y u z))) :=
  (Eq.trans (e2349 x (L y z (b u (1:X)))) (congrArg (fun j : X => (x*j)) (e16430 x y z u)))
theorem e17099 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L y z (b u (1:X)))) = (T x (L y u z)) :=
  (Eq.symm (e12439 (T x (L y u z)) (x*(K x (L y u z))) (T x (L y z (b u (1:X)))) (e2349 x (L y u z)) (e17098 x y z u)))
theorem e17100 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L y (b z (1:X)) u)) = (T x (L y u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L y u j))) (e12437 z))) (e17099 x y u (b z (1:X)))))
theorem e17101 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (L (b y (L y z u)) y w)) = (T x (b y (L y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e17007 y z u (b w (1:X))))) (e17100 x (b y (L y z u)) w y)))
theorem e17102 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (b (y*z) (y*(L z u w)))) = (T x (b z (L z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e209 z (L z u w) y))) (e17101 x z u w y))
theorem e17103 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b y (L y z u))) = (T x (a y z u)) :=
  (Eq.symm (e12526 (T x (a y z u)) (T x (b (z*y) (z*(L y z u)))) (T x (b y (L y z u))) (Eq.symm (e17097 x z y u)) (e17102 x z y z u)))
theorem e17104 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (a y z u))*(b (L y z u) y)) = ((b (L y z u) y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (L y z u) y))) (e17103 x y z u))) (e12841 x y (L y z u)))
theorem e17105 [Identities X] [FlexibleAll X] (x y z u : X) : ((L x y (K z u))*(b (L z u y) z)) = ((b (L z u y) z)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (L z u y) z))) (Eq.symm (e15531 x y z u)))) (e17104 x z u y))
theorem e17106 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z u))*(z*w)) = ((T z (a x y u))*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*w))) (Eq.symm (e12601 x y z u)))) (e2577 z (a x y u) w))
theorem e17107 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z u))*(u*w)) = ((T u (a z y x))*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(u*w))) (e9066 z y u x))) (e17106 z y u x w))
theorem e17108 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y (K z u))*(u*w)) = ((L u x (K z y))*w) :=
  (Eq.trans (e17107 x y z u w) (congrArg (fun j : X => (j*w)) (Eq.symm (e15531 u x z y))))
theorem e17109 [FlexibleAll X] (x y : X) : (b (b x (1:X)) (1:X)) = y → x = y :=
  fun h1 => (e12442 (b x (1:X)) x y (Eq.trans (congrArg (fun j : X => (b (b x (1:X)) j)) (e12436 x)) h1))
theorem e17110 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(b y (1:X))) (1:X)) = z → (y*(b x (1:X))) = z :=
  fun h1 => (e17109 (y*(b x (1:X))) z (Eq.trans (congrArg (fun j : X => (b j (1:X))) (e13110 y x)) h1))
theorem e17111 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(y*(b z (1:X)))) (1:X)) = u → ((z*(b y (1:X)))*(b x (1:X))) = u :=
  fun h1 => (e17110 x (z*(b y (1:X))) u (Eq.trans (congrArg (fun j : X => (b (x*j) (1:X))) (e13110 z y)) h1))
theorem e17112 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(y*(b z (1:X)))) (1:X)) = ((z*(b y (1:X)))*(b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e13110 y z))) (e13109 (y*(b z (1:X))) x)))
theorem e17113 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (1:X))*((b x (L x y z))*(b u (1:X)))) (1:X)) = ((u*(b (b x (1:X)) (1:X)))*(b (b x (L x y z)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e5885 x y z (b u (1:X))))) (e17112 (b x (L x y z)) (b x (1:X)) u))
theorem e17114 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(b (b y (L y z u)) (1:X)))*(b (b y (1:X)) (1:X))) = ((x*(b (b y (1:X)) (1:X)))*(b (b y (L y z u)) (1:X))) :=
  (e17111 (b y (1:X)) (b y (L y z u)) x ((x*(b (b y (1:X)) (1:X)))*(b (b y (L y z u)) (1:X))) (e17113 y z u x))
theorem e17115 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(b (b y (1:X)) (1:X)))*(b (b y (L y z u)) (1:X))) = ((x*(b (L y z u) y))*(b (b y (1:X)) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(b (b y (1:X)) (1:X)))) (e5925 y z u))) (e17114 x y z u)))
theorem e17116 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(b (b y (1:X)) (1:X)))*(b (b y (L y z u)) (1:X))) = ((x*(b (L y z u) y))*y) :=
  (Eq.trans (e17115 x y z u) (congrArg (fun j : X => ((x*(b (L y z u) y))*j)) (e12437 y)))
theorem e17117 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(b (b y (L y z u)) (1:X))) = ((x*(b (L y z u) y))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(b (b y (L y z u)) (1:X)))) (e12437 y))) (e17116 x y z u))
theorem e17118 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*(b (L y z u) y))*y) = ((x*y)*(b (L y z u) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e5925 y z u))) (e17117 x y z u)))
theorem e17119 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(b (L y z u) y)) ((x*y)*(b (L y z u) y))) = y :=
  (e117 (x*(b (L y z u) y)) y ((x*y)*(b (L y z u) y)) (e17118 x y z u))
theorem e17120 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((K (b (L x y z) x) (u*x))*(u*(b (L x y z) x))) ((b (L x y z) x)*(u*x))) = x :=
  (e12526 (b ((K (b (L x y z) x) (u*x))*(u*(b (L x y z) x))) ((b (L x y z) x)*(u*x))) (b (u*(b (L x y z) x)) ((u*x)*(b (L x y z) x))) x (e15818 (b (L x y z) x) (u*x) (u*(b (L x y z) x))) (e17119 u x y z))
theorem e17121 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((a x y (K z (u*z)))*(u*(b (L z y x) z))) ((b (L z y x) z)*(u*z))) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*(u*(b (L z y x) z))) ((b (L z y x) z)*(u*z)))) (e12589 z y x (u*z)))) (e17120 z y x u))
theorem e17122 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((a x y (K z u))*(u*(b (L z y x) z))) ((b (L z y x) z)*(u*z))) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((a x y j)*(u*(b (L z y x) z))) ((b (L z y x) z)*(u*z)))) (e12723 z u))) (e17121 x y z u))
theorem e17123 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L x y (K z u))*(b (L z u y) z)) ((b (L z u y) z)*(x*z))) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b (L z u y) z)*(x*z)))) (e17108 y u z x (b (L z u y) z)))) (e17122 y u z x))
theorem e17124 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b (L x y z) x)*u) ((b (L x y z) x)*(u*x))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((b (L x y z) x)*(u*x)))) (e17105 u z x y))) (e17123 u z x y))
theorem e17125 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (b (L x z u) x)) = x :=
  (e12499 (b (L x z u) x) y x x (e17124 x z u y))
theorem e17126 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x y (b (L (L x z u) w v5) (L x z u))) = x :=
  (e13093 x z u y (b (L (L x z u) w v5) (L x z u)) x (e17125 (L x z u) y w v5))
theorem e17127 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x y (L (b (L x z u) x) w v5)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e13130 x w v5 z u))) (e17126 x y w v5 z u))
theorem e17128 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (a z u x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e16902 z u x)))) (e17127 x y u z (L x u z) (z*u)))
theorem e17129 [Identities X] [FlexibleAll X] (x y z : X) : (K (a x y z) y) = (1:X) :=
  (Eq.symm (e12526 (1:X) (a x y (K z y)) (K (a x y z) y) (Eq.symm (e2737 x y z)) (e12590 x y z y)))
theorem e17130 [Identities X] [FlexibleAll X] (x y z : X) : (T (a x y z) y) = (a x y z) :=
  (e627 (a x y z) y (e17129 x y z))
theorem e17131 [Identities X] [FlexibleAll X] (x y z : X) : ((a x y z)*y) = (y*(a x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e17130 x y z))) (e23 y (a x y z))))
theorem e17132 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b x (1:X)) (b y z)) = u → (K x (b z y)) = u :=
  fun h1 => (e12815 (b z y) x u (Eq.trans (e12525 z y (b x (1:X))) h1))
theorem e17133 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (1:X)) (b y (b (x*z) (1:X)))) = (K (b x (1:X)) (b y (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (1:X)) (b y j))) (e13109 z x))) (e16745 (b x (1:X)) y (b z (1:X))))
theorem e17134 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (1:X)) (b y (b z (1:X)))) = (K x (b (b (x*z) (1:X)) y)) :=
  (Eq.symm (e17132 x y (b (x*z) (1:X)) (K (b x (1:X)) (b y (b z (1:X)))) (e17133 x y z)))
theorem e17135 [Identities X] [FlexibleAll X] (x y z u : X) : (K x (b (b (x*y) (1:X)) z)) = u → (K x (b (b y (1:X)) z)) = u :=
  fun h1 => (e17132 x z (b y (1:X)) u (Eq.trans (e17134 x z y) h1))
theorem e17136 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b (b y (1:X)) z)) = (K x ((x*y)*z)) :=
  (e17135 x y z (K x ((x*y)*z)) (e9073 x (x*y) z))
theorem e17137 [Identities X] [FlexibleAll X] (x y z : X) : (K x ((x*y)*z)) = (K x (y*z)) :=
  (Eq.symm (e13384 x y z (K x ((x*y)*z)) (e17136 x y z)))
theorem e17138 [Identities X] [FlexibleAll X] (x y z : X) : (K x ((y*x)*z)) = (K x (y*z)) :=
  (e12526 (K x ((y*x)*z)) (K x ((x*y)*z)) (K x (y*z)) (e15739 x y z) (e17137 x y z))
theorem e17139 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b y (y*z))) = (K x ((z*x)*(a y z x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13205 y z x))) (e16745 x y (y*z))))
theorem e17140 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b y (y*z))) = (K x (z*(a y z x))) :=
  (Eq.symm (e12439 (K x (z*(a y z x))) (K x ((z*x)*(a y z x))) (K x (b y (y*z))) (Eq.symm (e17138 x z (a y z x))) (e17139 x y z)))
theorem e17141 [Identities X] [FlexibleAll X] (x y z : X) : (K x (y*(a z y x))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e9 z y))) (e17140 x z y)))
theorem e17142 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (a z x y)) = (x*y) :=
  (Eq.symm (e12463 (x*y) z (T (x*y) (L z x y)) (T (x*y) (a z x y)) (Eq.symm (e13003 x y z)) (e13544 (x*y) z x y)))
theorem e17143 [Identities X] [FlexibleAll X] (x y z : X) : ((a x y z)*(y*z)) = ((y*z)*(a x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y z)*j)) (e17142 y z x))) (e23 (a x y z) (y*z)))
theorem e17144 [Identities X] [FlexibleAll X] (x y z : X) : ((K x ((a y z x)*z))*((z*x)*(a y z x))) = ((L x z (a y z x))*((a y z x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x ((a y z x)*z))*j)) (e17143 y z x))) (e16884 x (a y z x) z))
theorem e17145 [Identities X] [FlexibleAll X] (x y z : X) : ((K x (y*(a z y x)))*((y*x)*(a z y x))) = ((L x y (a z y x))*((a z y x)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*((y*x)*(a z y x)))) (e17131 z y x))) (e17144 x z y))
theorem e17146 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y (a z y x))*((a z y x)*y)) = ((K x y)*((y*x)*(a z y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((y*x)*(a z y x)))) (e17141 x y z))) (e17145 x y z)))
theorem e17147 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y (a z y x))*((a z y x)*y)) = ((x*y)*(a z y x)) :=
  (Eq.symm (e12439 ((x*y)*(a z y x)) ((K x y)*((y*x)*(a z y x))) ((L x y (a z y x))*((a z y x)*y)) (Eq.symm (e12831 x y (a z y x))) (e17146 x y z)))
theorem e17148 [Identities X] [FlexibleAll X] (x y z : X) : ((L x y (a z y x))*(y*(a z y x))) = ((x*y)*(a z y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y (a z y x))*j)) (e17131 z y x))) (e17147 x y z))
theorem e17149 [Identities X] [FlexibleAll X] (x y z : X) : ((x*y)*(a z y x)) = (x*(y*(a z y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(a z y x)))) (e17128 x y z y))) (e17148 x y z)))
theorem e17150 [Identities X] [FlexibleAll X] (x y : X) : (x*(a x x y)) = (R x x y) :=
  (Eq.symm (e17087 y x (x*(a x x y)) (e17149 y x x)))
theorem e17151 [Identities X] [FlexibleAll X] (x y : X) : (b (a x y (b y (1:X))) (1:X)) = (a y (b y (1:X)) x) :=
  (e12731 (a y (b y (1:X)) x) (a x y (b y (1:X))) (e17010 y x))
theorem e17152 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) y) = (b z (1:X)) → (a y x (b x (1:X))) = z :=
  fun h1 => (e12494 (a y x (b x (1:X))) (1:X) z (Eq.trans (e17151 y x) h1))
theorem e17153 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) y (b y (1:X))) = (a y (b y (1:X)) x) :=
  (e17152 y (b x (1:X)) (a y (b y (1:X)) x) (e17048 y x))
theorem e17154 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (1:X)) y) = (a x x (b y (1:X))) :=
  (e12526 (a x (b x (1:X)) y) (a (b y (1:X)) x (b x (1:X))) (a x x (b y (1:X))) (Eq.symm (e17153 y x)) (e17036 (b y (1:X)) x))
theorem e17155 [Identities X] [FlexibleAll X] (x y z : X) : (s x (a x y z)) = (b (a x y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e8513 x y z))) (e12756 x (a x y z)))
theorem e17156 [Identities X] [FlexibleAll X] (x y z : X) : (s x (x*(a x y z))) = (b x (s x (a x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e8514 x y z))) (e12881 x (a x y z)))
theorem e17157 [Identities X] [FlexibleAll X] (x y z : X) : (s x (x*(a x y z))) = (b x (b (a x y z) x)) :=
  (Eq.trans (e17156 x y z) (congrArg (fun j : X => (b x j)) (e17155 x y z)))
theorem e17158 [Identities X] (x y z : X) : (T x (a x y z)) = x :=
  (e1 (a x y z) x (e8513 x y z))
theorem e17159 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (1:X)) (T y x)) = (s y (b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b x (1:X)))) (e12482 y x))) (e12875 (T y x) (b x (1:X)))))
theorem e17160 [Identities X] [FlexibleAll X] (x y z : X) : (s x (b (a x y z) (1:X))) = (b (b (a x y z) (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (a x y z) (1:X)) j)) (e17158 x y z))) (e17159 (a x y z) x)))
theorem e17161 [Identities X] [FlexibleAll X] (x y : X) : (x*(L y (b y (1:X)) x)) = (s x (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(L j (b y (1:X)) x))) (e12437 y))) (e13250 x (b y (1:X))))
theorem e17162 [Identities X] [FlexibleAll X] (x y z : X) : (s x (b (a x y z) (1:X))) = (x*(a x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e13154 x y z (b (a x y z) (1:X))))) (e17161 x (a x y z))))
theorem e17163 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (a x y z) (1:X)) x) = (x*(a x y z)) :=
  (e12526 (b (b (a x y z) (1:X)) x) (s x (b (a x y z) (1:X))) (x*(a x y z)) (Eq.symm (e17160 x y z)) (e17162 x y z))
theorem e17164 [Identities X] [FlexibleAll X] (x y z : X) : (s x (x*(a x y z))) = (b (a x y z) (1:X)) :=
  (e12495 (b (a x y z) (1:X)) x (x*(a x y z)) (e17163 x y z))
theorem e17165 [Identities X] [FlexibleAll X] (x y z : X) : (b x (b (a x y z) x)) = (b (a x y z) (1:X)) :=
  (e12526 (b x (b (a x y z) x)) (s x (x*(a x y z))) (b (a x y z) (1:X)) (Eq.symm (e17157 x y z)) (e17164 x y z))
theorem e17166 [Identities X] [FlexibleAll X] (x y z : X) : (x*(b (a x y z) (1:X))) = (b (a x y z) x) :=
  (e12642 x (b (a x y z) x) (b (a x y z) (1:X)) (e17165 x y z))
theorem e17167 [Identities X] [FlexibleAll X] (x y : X) : (b (a x (b x (1:X)) y) x) = (x*(a y x (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e17010 x y))) (e17166 x (b x (1:X)) y)))
theorem e17168 [Identities X] [FlexibleAll X] (x y : X) : (b (a x (b x (1:X)) y) x) = (x*(a x x y)) :=
  (Eq.trans (e17167 x y) (congrArg (fun j : X => (x*j)) (e17036 y x)))
theorem e17169 [Identities X] [FlexibleAll X] (x y : X) : (b (a x (b x (1:X)) y) x) = (R x x y) :=
  (e12526 (b (a x (b x (1:X)) y) x) (x*(a x x y)) (R x x y) (e17168 x y) (e17150 x y))
theorem e17170 [Identities X] [FlexibleAll X] (x y : X) : (b (a x x (b y (1:X))) x) = (R x x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e17154 x y))) (e17169 x y))
theorem e17171 [Identities X] [FlexibleAll X] (x y : X) : (a x y (b y x)) = (a y y x) :=
  (e12526 (a x y (b y x)) (a x y (b y (1:X))) (a y y x) (Eq.symm (e17033 x y)) (e17036 x y))
theorem e17172 [Identities X] (x y z u : X) : (b (x*((y*(K (b z (1:X)) z))*u)) ((x*((K (b z (1:X)) z)*y))*u)) = (a x (y*(K (b z (1:X)) z)) u) :=
  (Eq.symm (Eq.trans (e267 x (y*(K (b z (1:X)) z)) u) (congrArg (fun j : X => (b (x*((y*(K (b z (1:X)) z))*u)) (j*u))) (Eq.symm (e12445 x z y)))))
theorem e17173 [Identities X] (x y z u : X) : (b (x*(y*((K (b z (1:X)) z)*u))) ((x*((K (b z (1:X)) z)*y))*u)) = (a x (y*(K (b z (1:X)) z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) ((x*((K (b z (1:X)) z)*y))*u))) (e15964 y z u))) (e17172 x y z u))
theorem e17174 [Identities X] (x y z u : X) : ((x*((K (b y (1:X)) y)*z))*u) = ((x*z)*((K (b y (1:X)) y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e3410 x z y))) (e15964 (x*z) y u))
theorem e17175 [Identities X] (x y z u : X) : (b (x*(y*((K (b z (1:X)) z)*u))) ((x*((K (b z (1:X)) z)*y))*u)) = (a x y ((K (b z (1:X)) z)*u)) :=
  (Eq.symm (Eq.trans (e267 x y ((K (b z (1:X)) z)*u)) (congrArg (fun j : X => (b (x*(y*((K (b z (1:X)) z)*u))) j)) (Eq.symm (e17174 x z y u)))))
theorem e17176 [Identities X] (x y z u : X) : (a x (y*(K (b z (1:X)) z)) u) = (a x y ((K (b z (1:X)) z)*u)) :=
  (e12526 (a x (y*(K (b z (1:X)) z)) u) (b (x*(y*((K (b z (1:X)) z)*u))) ((x*((K (b z (1:X)) z)*y))*u)) (a x y ((K (b z (1:X)) z)*u)) (Eq.symm (e17173 x y z u)) (e17175 x y z u))
theorem e17177 [Identities X] (x y z u : X) : (a x ((K (b y (1:X)) y)*z) u) = (a x z ((K (b y (1:X)) y)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j u)) (Eq.symm (e579 y z)))) (e17176 x z y u))
theorem e17178 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y ((K (b z (1:X)) z)*u)) = (a x y u) :=
  (Eq.symm (e12439 (a x y u) (b (x*(y*u)) ((x*y)*u)) (a x y ((K (b z (1:X)) z)*u)) (e267 x y u) (e13323 x y z u)))
theorem e17179 [Identities X] [FlexibleAll X] (x y z u : X) : (a x ((K (b y (1:X)) y)*z) u) = (a x z u) :=
  (e12526 (a x ((K (b y (1:X)) y)*z) u) (a x z ((K (b y (1:X)) y)*u)) (a x z u) (e17177 x y z u) (e17178 x z y u))
theorem e17180 [Identities X] [FlexibleAll X] (x y z : X) : (a x (s (1:X) y) z) = (a x (b y (1:X)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j z)) (e15266 (1:X) y))) (e17179 x (1:X) (s (1:X) y) z)))
theorem e17181 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (b y (K z y))) = (a x (b x (1:X)) (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x (1:X)) j)) (e12955 y z))) (e17068 x (b y (1:X)) z))
theorem e17182 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (1:X)) (b y (K z y))) = u → (a y x (b x (1:X))) = u :=
  fun h1 => (e17050 x y u (Eq.trans (Eq.symm (e17181 x y z)) h1))
theorem e17183 [Identities X] [FlexibleAll X] (x y : X) : (b (L x y (b y (1:X))) (((b y (1:X))*y)*x)) = (a (b y (1:X)) y x) :=
  (Eq.symm (Eq.trans (e267 (b y (1:X)) y x) (congrArg (fun j : X => (b j (((b y (1:X))*y)*x))) (e12529 y x))))
theorem e17184 [Identities X] [FlexibleAll X] (x y : X) : (b (L x y (b y (1:X))) ((1:X)*x)) = (a (b y (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y (b y (1:X))) (j*x))) (e12436 y))) (e17183 x y))
theorem e17185 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (1:X)) x y) = z → (a x (b x (1:X)) y) = z :=
  fun h1 => (e17038 y x z (Eq.trans (e17184 y x) h1))
theorem e17186 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x (1:X)) (b y (1:X))) = (a y x (b x (1:X))) :=
  (Eq.symm (e12439 (a y x (b x (1:X))) (b (a x (b x (1:X)) y) (1:X)) (a x (b x (1:X)) (b y (1:X))) (Eq.symm (e17010 x y)) (e17048 x y)))
theorem e17187 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (b y (K z y))) = (a y x (b x (1:X))) :=
  (e12526 (a x (b x (1:X)) (b y (K z y))) (a x (b x (1:X)) (b y (1:X))) (a y x (b x (1:X))) (e17181 x y z) (e17186 x y))
theorem e17188 [Identities X] [FlexibleAll X] (x y z : X) : (a (s (1:X) x) x (b y (K z y))) = (a y (s (1:X) x) (b (s (1:X) x) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (s (1:X) x) j (b y (K z y)))) (e97 (1:X) x))) (e17187 (s (1:X) x) y z))
theorem e17189 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (1:X)) x (b y (K z y))) = (a y (s (1:X) x) (b (s (1:X) x) (1:X))) :=
  (e12526 (a (b x (1:X)) x (b y (K z y))) (a (s (1:X) x) x (b y (K z y))) (a y (s (1:X) x) (b (s (1:X) x) (1:X))) (Eq.symm (e11410 x x (b y (K z y)))) (e17188 x y z))
theorem e17190 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) (b y (K z y))) = (a y (s (1:X) x) (b (s (1:X) x) (1:X))) :=
  (e17185 x (b y (K z y)) (a y (s (1:X) x) (b (s (1:X) x) (1:X))) (e17189 x y z))
theorem e17191 [Identities X] [FlexibleAll X] (x y : X) : (a x (s (1:X) y) (b (s (1:X) y) (1:X))) = (a x y (b y (1:X))) :=
  (Eq.symm (e17182 y x (1:X) (a x (s (1:X) y) (b (s (1:X) y) (1:X))) (e17190 y x (1:X))))
theorem e17192 [Identities X] [FlexibleAll X] (x y : X) : (a x (b y (1:X)) (b (s (1:X) y) (1:X))) = (a x y (b y (1:X))) :=
  (e12526 (a x (b y (1:X)) (b (s (1:X) y) (1:X))) (a x (s (1:X) y) (b (s (1:X) y) (1:X))) (a x y (b y (1:X))) (Eq.symm (e17180 x y (b (s (1:X) y) (1:X)))) (e17191 x y))
theorem e17193 [Identities X] [FlexibleAll X] (x y : X) : (a x (b y (1:X)) (b (b y (1:X)) (1:X))) = (a x y (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b y (1:X)) (b j (1:X)))) (e12528 y))) (e17192 x y))
theorem e17194 [Identities X] [FlexibleAll X] (x y : X) : (a x (b y (1:X)) (b (b y (1:X)) x)) = (a x y (b y (1:X))) :=
  (Eq.symm (e12526 (a x y (b y (1:X))) (a x (b y (1:X)) (b (b y (1:X)) (1:X))) (a x (b y (1:X)) (b (b y (1:X)) x)) (Eq.symm (e17193 x y)) (e17033 x (b y (1:X)))))
theorem e17195 [Identities X] [FlexibleAll X] (x y : X) : (a x (b y (1:X)) (b (b y (1:X)) x)) = (a y y x) :=
  (Eq.symm (e12439 (a y y x) (a x y (b y (1:X))) (a x (b y (1:X)) (b (b y (1:X)) x)) (Eq.symm (e17036 x y)) (e17194 x y)))
theorem e17196 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) (b x (1:X)) y) = (a x x y) :=
  (e12526 (a (b x (1:X)) (b x (1:X)) y) (a y (b x (1:X)) (b (b x (1:X)) y)) (a x x y) (Eq.symm (e17171 y (b x (1:X)))) (e17195 y x))
theorem e17197 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b y (1:X))) ((b x (1:X))*(b y (1:X)))) = (a x (b x (1:X)) y) :=
  (e12526 (b (b x (b y (1:X))) ((b x (1:X))*(b y (1:X)))) (a (b y (1:X)) x (b x (1:X))) (a x (b x (1:X)) y) (e17015 x (b y (1:X))) (e17153 y x))
theorem e17198 [Identities X] [FlexibleAll X] (x y : X) : (b (b x (b y (1:X))) (b (y*x) (1:X))) = (a x (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (b y (1:X))) j)) (e13109 x y))) (e17197 x y))
theorem e17199 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) y) = (b z (b (y*x) (1:X))) → (b x (b y (1:X))) = z :=
  fun h1 => (e12494 (b x (b y (1:X))) (b (y*x) (1:X)) z (Eq.trans (e17198 x y) h1))
theorem e17200 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (b x (1:X)) (a x y z)) = (b u (b (x*(a x y z)) (1:X))) → (b x (b (a x y z) (1:X))) = u :=
  fun h1 => (e17199 x (a x y z) u (Eq.trans h1 (Eq.symm (congrArg (fun j : X => (b u (b j (1:X)))) (e8514 x y z)))))
theorem e17201 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (a x z u)) = (1:X) :=
  (e2736 (a x z u) y x (e13154 x z u y))
theorem e17202 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y (a x z u)) = (b w w) :=
  (Eq.symm (e12439 (b w w) (1:X) (a x y (a x z u)) (e243 w) (e17201 x y z u)))
theorem e17203 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(a x y z)) (1:X)) = (b x (b (a x y z) (1:X))) :=
  (Eq.symm (e17200 x y z (b (x*(a x y z)) (1:X)) (e17202 x (b x (1:X)) y z (b (x*(a x y z)) (1:X)))))
theorem e17204 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x (1:X)) (a x y z)) = (b (x*(a x y z)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17163 x y z))) (e17041 (a x y z) x)))
theorem e17205 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x (1:X)) (a x y z)) = (b x (b (a x y z) (1:X))) :=
  (Eq.symm (e12439 (b x (b (a x y z) (1:X))) (b (x*(a x y z)) (1:X)) (s (b x (1:X)) (a x y z)) (Eq.symm (e17203 x y z)) (e17204 x y z)))
theorem e17206 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (1:X)) (b (a (b x (1:X)) y z) (1:X))) = (s x (a (b x (1:X)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (a (b x (1:X)) y z))) (e12437 x))) (e17205 (b x (1:X)) y z)))
theorem e17207 [Identities X] [FlexibleAll X] (x y z : X) : (K (a x x y) z) = (1:X) :=
  (Eq.symm (e12526 (1:X) (a y x (K z x)) (K (a x x y) z) (Eq.symm (e2737 y x z)) (e15080 y x z x)))
theorem e17208 [Identities X] [FlexibleAll X] (x y z : X) : (T (a x x y) z) = (a x x y) :=
  (e627 (a x x y) z (e17207 x y z))
theorem e17209 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (a y y z)) = u → (b (a y y z) x) = u :=
  fun h1 => (e12743 x (a y y z) u (Eq.trans (congrArg (fun j : X => (s x j)) (e17208 y z (b (a y y z) x))) h1))
theorem e17210 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (1:X)) (b (a (b x (1:X)) (b x (1:X)) y) (1:X))) = z → (b (a (b x (1:X)) (b x (1:X)) y) x) = z :=
  fun h1 => (e17209 x (b x (1:X)) y z (Eq.trans (Eq.symm (e17206 x (b x (1:X)) y)) h1))
theorem e17211 [Identities X] [FlexibleAll X] (x y : X) : (b x (b (a x x y) (1:X))) = (b (R x x y) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17150 x y))) (e17203 x x y)))
theorem e17212 [Identities X] [FlexibleAll X] (x y : X) : (b (R (b x (1:X)) (b x (1:X)) y) (1:X)) = (b (a (b x (1:X)) (b x (1:X)) y) x) :=
  (Eq.symm (e17210 x y (b (R (b x (1:X)) (b x (1:X)) y) (1:X)) (e17211 (b x (1:X)) y)))
theorem e17213 [Identities X] [FlexibleAll X] (x y : X) : (b (a (b x (1:X)) (b x (1:X)) (b y (1:X))) x) = (b (b (L x x y) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e13120 x x y))) (e17212 x (b y (1:X)))))
theorem e17214 [Identities X] [FlexibleAll X] (x y : X) : (b (a (b x (1:X)) (b x (1:X)) (b y (1:X))) x) = (L x x y) :=
  (Eq.symm (e12439 (L x x y) (b (b (L x x y) (1:X)) (1:X)) (b (a (b x (1:X)) (b x (1:X)) (b y (1:X))) x) (Eq.symm (e12437 (L x x y))) (e17213 x y)))
theorem e17215 [Identities X] [FlexibleAll X] (x y : X) : (b (a x x (b y (1:X))) x) = (L x x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e17196 x (b y (1:X))))) (e17214 x y))
theorem e17216 [Identities X] [FlexibleAll X] (x y : X) : (R x x y) = (L x x y) :=
  (e12526 (R x x y) (b (a x x (b y (1:X))) x) (L x x y) (Eq.symm (e17170 x y)) (e17215 x y))
theorem e17217 [Identities X] [FlexibleAll X] (x y : X) : (x*(a x x y)) = (L x x y) :=
  (e12526 (x*(a x x y)) (R x x y) (L x x y) (e17150 x y) (e17216 x y))
theorem e17218 [Identities X] [FlexibleAll X] (x y : X) : (b x (L x x y)) = (a x x y) :=
  (e117 x (a x x y) (L x x y) (e17217 x y))
theorem e17219 [Identities X] [FlexibleAll X] (x y : X) : (L x (b x (1:X)) (b y (1:X))) = (b (L (b x (1:X)) x y) (1:X)) :=
  (e12526 (L x (b x (1:X)) (b y (1:X))) (R x (b x (1:X)) (b y (1:X))) (b (L (b x (1:X)) x y) (1:X)) (Eq.symm (e13137 x (b y (1:X)))) (e13119 x x y))
theorem e17220 [Identities X] [FlexibleAll X] (x y : X) : (L x (b x (1:X)) (b y (1:X))) = (b (b y (s y x)) (1:X)) :=
  (Eq.trans (e17219 x y) (congrArg (fun j : X => (b j (1:X))) (e12728 x y)))
theorem e17221 [Identities X] [FlexibleAll X] (x y : X) : (s (b x (1:X)) (b y (1:X))) = (b (b y x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b y j) (1:X))) (e12437 x))) (e13114 y (b x (1:X)))))
theorem e17222 [Identities X] [FlexibleAll X] (x y : X) : (R (b x (1:X)) y x) = (b x (1:X)) :=
  (e830 (b x (1:X)) y x (b x (1:X)) (e12706 x y))
theorem e17223 [Identities X] [FlexibleAll X] (x y z u : X) : (((L (b x (1:X)) y z)*u)*x) = ((L (b x (1:X)) y z)*(u*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j y z)*(u*x))) (e17222 x u))) (e169 (b x (1:X)) u x y z)))
theorem e17224 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (L (b x (1:X)) z u)) = x :=
  (e230 (L (b x (1:X)) z u) y x x (e17223 x z u y))
theorem e17225 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b z (s z x))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e110 x z))) (e17224 x y x (s z x)))
theorem e17226 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(b y (s y (b x (1:X))))) = (b x (b y (s y (b x (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y (s y (b x (1:X)))))) (e17225 (b x (1:X)) x y))) (e12750 x (b y (s y (b x (1:X))))))
theorem e17227 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(b (s (b (s (b y (1:X)) (b x (1:X))) (1:X)) y) (1:X))) = (b x (b (b y (1:X)) (s (b y (1:X)) (b x (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (Eq.symm (e17040 (s (b y (1:X)) (b x (1:X))) y)))) (e17226 x (b y (1:X))))
theorem e17228 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(b (s (b (b (b x y) (1:X)) (1:X)) y) (1:X))) = (b x (b (b y (1:X)) (s (b y (1:X)) (b x (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(b (s (b j (1:X)) y) (1:X)))) (e17221 y x))) (e17227 x y))
theorem e17229 [Identities X] [FlexibleAll X] (x y : X) : (b x (b (b y (1:X)) (s (b y (1:X)) (b x (1:X))))) = ((b x (1:X))*(b (s (b x y) y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(b (s j y) (1:X)))) (e12437 (b x y)))) (e17228 x y)))
theorem e17230 [Identities X] [FlexibleAll X] (x y : X) : (b x (b (b y (1:X)) (s (b y (1:X)) (b x (1:X))))) = ((b x (1:X))*(b (b y (s y x)) (1:X))) :=
  (Eq.trans (e17229 x y) (congrArg (fun j : X => ((b x (1:X))*(b j (1:X)))) (e13024 x y)))
theorem e17231 [Identities X] [FlexibleAll X] (x y : X) : (b x (b (b y (1:X)) (s (b y (1:X)) (b x (1:X))))) = (b ((b y (s y x))*x) (1:X)) :=
  (Eq.symm (e12439 (b ((b y (s y x))*x) (1:X)) ((b x (1:X))*(b (b y (s y x)) (1:X))) (b x (b (b y (1:X)) (s (b y (1:X)) (b x (1:X))))) (Eq.symm (e13109 x (b y (s y x)))) (e17230 x y)))
theorem e17232 [Identities X] [FlexibleAll X] (x y : X) : (b x (b (b y (1:X)) (s (b y (1:X)) (b x (1:X))))) = (b (x*(b y (s y x))) (1:X)) :=
  (Eq.trans (e17231 x y) (congrArg (fun j : X => (b j (1:X))) (e13031 y x)))
theorem e17233 [Identities X] [FlexibleAll X] (x y : X) : (b x (b (b y (1:X)) (b (b x y) (1:X)))) = (b (x*(b y (s y x))) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (b (b y (1:X)) j))) (e17221 y x))) (e17232 x y))
theorem e17234 [Identities X] [FlexibleAll X] (x y : X) : (b (x*(b y (s y x))) (1:X)) = (b x (b (s (b x y) y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e13112 y (b x y)))) (e17233 x y)))
theorem e17235 [Identities X] [FlexibleAll X] (x y : X) : (b (x*(b y (s y x))) (1:X)) = (b x (b (b y (s y x)) (1:X))) :=
  (Eq.trans (e17234 x y) (congrArg (fun j : X => (b x (b j (1:X)))) (e13024 x y)))
theorem e17236 [Identities X] (x y z u w : X) : (T (L x y z) u) = (L w y z) → (T x u) = w :=
  fun h1 => (e12492 (T x u) y z w (Eq.trans (e41 x u y z) h1))
theorem e17237 [Identities X] (x y z : X) : (b (x*(y*z)) ((x*y)*((b (L z y x) z)*(b (x*y) (x*(y*z)))))) = (T (a x y z) (b (x*y) (x*(y*z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (x*y) (x*(y*z))))) (Eq.symm (e5844 x y z)))) (e11143 (b (L z y x) z) (x*y) (x*(y*z)))))
theorem e17238 [Identities X] (x y z : X) : (b (x*(y*z)) ((x*y)*((b (L z y x) z)*(L z y x)))) = (T (a x y z) (b (x*y) (x*(y*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*z)) ((x*y)*((b (L z y x) z)*j)))) (Eq.symm (e30 z y x)))) (e17237 x y z))
theorem e17239 [Identities X] (x y z : X) : (T (a x y z) (b (x*y) (x*(y*z)))) = (b (x*(y*z)) ((x*y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*z)) ((x*y)*j))) (e5889 z y x))) (e17238 x y z)))
theorem e17240 [Identities X] (x y z : X) : (T (a x y z) (b (x*y) (x*(y*z)))) = (a x y z) :=
  (Eq.symm (e12439 (a x y z) (b (x*(y*z)) ((x*y)*z)) (T (a x y z) (b (x*y) (x*(y*z)))) (e267 x y z) (e17239 x y z)))
theorem e17241 [Identities X] (x y z : X) : (T (a x y z) (L z y x)) = (a x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (a x y z) j)) (Eq.symm (e30 z y x)))) (e17240 x y z))
theorem e17242 [Identities X] (x y z : X) : (T (L x y z) (a z y x)) = (L x y z) :=
  (e1 (a z y x) (L x y z) (e17241 z y x))
theorem e17243 [Identities X] (x y z : X) : (T x (a y z x)) = x :=
  (e17236 x z y (a y z x) x (e17242 x z y))
theorem e17244 [Identities X] (x y z : X) : (T (a x y z) z) = (a x y z) :=
  (e1 z (a x y z) (e17243 z x y))
theorem e17245 [Identities X] (x y z u : X) : (T x y) = (a z u y) → (a z u y) = x :=
  fun h1 => (e12483 (a z u y) y x (Eq.trans (e17244 z u y) (Eq.symm h1)))
theorem e17246 [Identities X] [FlexibleAll X] (x y : X) : (L (T (b x (1:X)) y) x y) = (b y (b x y)) :=
  (e12526 (L (T (b x (1:X)) y) x y) (T (L (b x (1:X)) x y) y) (b y (b x y)) (e41 (b x (1:X)) y x y) (e12749 x y))
theorem e17247 [Identities X] (x y z u w : X) : (x*(L (T (T y x) z) u w)) = ((L (T y z) u w)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(L j u w))) (e63 y z x))) (e77 x (T y z) u w))
theorem e17248 [Identities X] [FlexibleAll X] (x y z : X) : (L (T (b x (1:X)) y) z x) = (T (b x (1:X)) y) :=
  (Eq.trans (e41 (b x (1:X)) y z x) (congrArg (fun j : X => (T j y)) (e12708 x z)))
theorem e17249 [Identities X] [FlexibleAll X] (x y z u : X) : (L (T (T (b x (1:X)) y) z) u x) = (T (T (b x (1:X)) y) z) :=
  (Eq.trans (e41 (T (b x (1:X)) y) z u x) (congrArg (fun j : X => (T j z)) (e17248 x y u)))
theorem e17250 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : ((x*y)*(L (T (T (b x (1:X)) z) u) w v5)) = v6 → (x*(y*(L (T (T (b x (1:X)) z) u) w v5))) = v6 :=
  fun h1 => (e16984 x y (T (T (b x (1:X)) z) u) w v5 v6 (Eq.trans (congrArg (fun j : X => ((x*y)*(L j w v5))) (e17249 x z u y)) h1))
theorem e17251 [Identities X] (x y z u : X) : (T x (b (L x y z) u)) = (T x (b x u)) :=
  (e17236 x y z (b (L x y z) u) (T x (b x u)) (e3510 x y z u))
theorem e17252 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (L x y z) u)) = (T x u) :=
  (Eq.symm (e12439 (T x u) (T x (b x u)) (T x (b (L x y z) u)) (Eq.symm (e12459 x u)) (e17251 x y z u)))
theorem e17253 [Identities X] [FlexibleAll X] (x y : X) : (T (b x (1:X)) (x*y)) = (T (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (1:X)) j)) (e13135 x y))) (e17252 (b x (1:X)) x y y))
theorem e17254 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(L (T (T (b x (1:X)) y) z) u w)) = ((L (T (b x (1:X)) z) u w)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(L (T j z) u w))) (e17253 x y))) (e17247 (x*y) (b x (1:X)) z u w))
theorem e17255 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(y*(L (T (T (b x (1:X)) y) z) u w))) = ((L (T (b x (1:X)) z) u w)*(x*y)) :=
  (e17250 x y y z u w ((L (T (b x (1:X)) z) u w)*(x*y)) (e17254 x y z u w))
theorem e17256 [Identities X] [FlexibleAll X] (x y z u w : X) : ((L (T (b x (1:X)) y) z u)*(x*w)) = (x*((L (T (b x (1:X)) y) z u)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e17247 w (b x (1:X)) y z u))) (e17255 x w y z u)))
theorem e17257 [Identities X] [FlexibleAll X] (x y z : X) : (x*((L (T (b x (1:X)) y) x y)*z)) = ((b y (b x y))*(x*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*z))) (e17246 x y))) (e17256 x y x y z)))
theorem e17258 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (b y x))*(y*z)) = (y*((b x (b y x))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(j*z))) (e17246 y x))) (e17257 y x z)))
theorem e17259 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*((b y (b x y))*z)) (((b y (b x y))*x)*z)) = (a (b y (b x y)) x z) :=
  (Eq.symm (Eq.trans (e267 (b y (b x y)) x z) (congrArg (fun j : X => (b j (((b y (b x y))*x)*z))) (e17258 y x z))))
theorem e17260 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*((b y (b x y))*z)) ((x*(b y (b x y)))*z)) = (a (b y (b x y)) x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*((b y (b x y))*z)) (j*z))) (e13042 y x))) (e17259 x y z))
theorem e17261 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (b y x)) y z) = (a y (b x (b y x)) z) :=
  (Eq.symm (e13324 y (b x (b y x)) z (a (b x (b y x)) y z) (e17260 y x z)))
theorem e17262 (x y z : X) : (x*(b y (y*(b x z)))) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e9 y (b x z))))) (e3 x z))
theorem e17263 [Identities X] [FlexibleAll X] (x y : X) : ((x*y)*(b y (b x y))) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(b y j))) (e12764 y x))) (e17262 (x*y) y y))
theorem e17264 [Identities X] [FlexibleAll X] (x y z : X) : (T x (y*x)) = z → ((b x (b y x))*(y*x)) = z :=
  fun h1 => (e12581 (y*x) (b x (b y x)) z (Eq.trans (congrArg (fun j : X => (T j (y*x))) (e17263 y x)) h1))
theorem e17265 [Identities X] [FlexibleAll X] (x y : X) : (T x (s y x)) = (T x y) :=
  (Eq.symm (e12439 (T x y) (T x (b x y)) (T x (s y x)) (Eq.symm (e12459 x y)) (e2238 x y)))
theorem e17266 [Identities X] [FlexibleAll X] (x y : X) : (T x (y*x)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e15 y x))) (e17265 x (y*x))))
theorem e17267 [Identities X] [FlexibleAll X] (x y : X) : (T x y) = ((b x (b y x))*(y*x)) :=
  (Eq.symm (e17264 x y (T x y) (e17266 x y)))
theorem e17268 [Identities X] [FlexibleAll X] (x y : X) : (b (T x y) (((b x (b y x))*y)*x)) = (a (b x (b y x)) y x) :=
  (Eq.symm (Eq.trans (e267 (b x (b y x)) y x) (congrArg (fun j : X => (b j (((b x (b y x))*y)*x))) (Eq.symm (e17267 x y)))))
theorem e17269 [Identities X] [FlexibleAll X] (x y : X) : (b (T x y) ((y*(b x (b y x)))*x)) = (a (b x (b y x)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) (j*x))) (e13042 x y))) (e17268 x y))
theorem e17270 [Identities X] (x y z : X) : (b (T x y) (z*x)) = ((K y x)*(T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e23 x z))) (e3473 x y (T z x)))
theorem e17271 [Identities X] (x y z : X) : (T ((K x y)*z) y) = (b (T y x) (z*y)) :=
  (Eq.symm (e12439 (b (T y x) (z*y)) ((K x y)*(T z y)) (T ((K x y)*z) y) (e17270 y x z) (e14749 x y z)))
theorem e17272 [Identities X] [FlexibleAll X] (x y : X) : (T ((K x y)*(x*(b y (b x y)))) y) = (a (b y (b x y)) x y) :=
  (Eq.symm (e12439 (a (b y (b x y)) x y) (b (T y x) ((x*(b y (b x y)))*y)) (T ((K x y)*(x*(b y (b x y)))) y) (Eq.symm (e17269 y x)) (e17271 x y (x*(b y (b x y))))))
theorem e17273 [Identities X] [FlexibleAll X] (x y : X) : (T ((T x y)*(b y (b x y))) y) = (a (b y (b x y)) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e2577 x y (b y (b x y))))) (e17272 x y))
theorem e17274 [Identities X] [FlexibleAll X] (x y : X) : (T (x*(b y (s y x))) y) = (a (b y (b x y)) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e13037 x y))) (e17273 x y))
theorem e17275 [Identities X] [FlexibleAll X] (x y : X) : (T (x*(b y (s y x))) y) = (a x (b y (b x y)) y) :=
  (Eq.symm (e12439 (a x (b y (b x y)) y) (a (b y (b x y)) x y) (T (x*(b y (s y x))) y) (Eq.symm (e17261 y x y)) (e17274 x y)))
theorem e17276 [Identities X] [FlexibleAll X] (x y : X) : (a x (b y (b x y)) y) = (x*(b y (s y x))) :=
  (e17245 (x*(b y (s y x))) y x (b y (b x y)) (e17275 x y))
theorem e17277 (x y z u : X) : (L (b (L x y z) x) (L x y z) (z*y)) = u → (a z y x) = u :=
  fun h1 => (e13324 z y x u (Eq.trans (Eq.symm (e3506 x y z x)) h1))
theorem e17278 (x y z u : X) : (L (b (L x y z) x) (b (z*y) (z*(y*x))) (z*y)) = u → (a z y x) = u :=
  fun h1 => (e17277 x y z u (Eq.trans (congrArg (fun j : X => (L (b (L x y z) x) j (z*y))) (e30 x y z)) h1))
theorem e17279 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (b (a z u z) w)) = (L x y w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e3 (a z u z) w))) (e15853 x y z u (b (a z u z) w))))
theorem e17280 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (L z u z)) = (L x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e13707 z u (1:X) (1:X))))) (e17279 x y (1:X) (1:X) z))
theorem e17281 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (L x y z) x) u x) = (b (L x y z) x) :=
  (e12526 (L (b (L x y z) x) u x) (L (b (L x y z) x) u (L x (1:X) x)) (b (L x y z) x) (Eq.symm (e17280 (b (L x y z) x) u x (1:X))) (e13193 x y z u (1:X) x))
theorem e17282 [Identities X] [FlexibleAll X] (x y : X) : (b (L (x*y) y x) (x*y)) = (a x y (x*y)) :=
  (Eq.symm (e17278 (x*y) y x (b (L (x*y) y x) (x*y)) (e17281 (x*y) y x (b (x*y) (x*(y*(x*y)))))))
theorem e17283 [Identities X] [FlexibleAll X] (x y : X) : (b (x*y) (L (x*y) y x)) = (b (a x y (x*y)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17282 x y))) (e17008 (x*y) y x)))
theorem e17284 [Identities X] [FlexibleAll X] (x y : X) : (b (a (x*y) (b y (b x y)) ((x*y)*(b y (b x y)))) (1:X)) = (b y (L ((x*y)*(b y (b x y))) (b y (b x y)) (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L ((x*y)*(b y (b x y))) (b y (b x y)) (x*y)))) (e17263 x y))) (e17283 (x*y) (b y (b x y)))))
theorem e17285 [Identities X] [FlexibleAll X] (x y : X) : (b (a (x*y) (b y (b x y)) ((x*y)*(b y (b x y)))) (1:X)) = (b y (L y (b y (b x y)) (x*y))) :=
  (Eq.trans (e17284 x y) (congrArg (fun j : X => (b y (L j (b y (b x y)) (x*y)))) (e17263 x y)))
theorem e17286 [Identities X] [FlexibleAll X] (x y : X) : (b (a (x*y) (b y (b x y)) y) (1:X)) = (b y (L y (b y (b x y)) (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a (x*y) (b y (b x y)) j) (1:X))) (e17263 x y))) (e17285 x y))
theorem e17287 [Identities X] [FlexibleAll X] (x y : X) : (b x (b x (y*((b y x)*x)))) = (a x (b x y) ((b y x)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b x (y*((b y x)*x))))) (e12912 x y))) (e15073 x y ((b y x)*x)))
theorem e17288 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x y) ((b y x)*x)) = (b x (L x (b y x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e1253 x y x))) (e17287 x y)))
theorem e17289 [Identities X] [FlexibleAll X] (x y : X) : (b (b x y) x) = ((b y x)*x) :=
  (e117 (b x y) ((b y x)*x) x (e12912 x y))
theorem e17290 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x y) z y) = (a (b y x) z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z y)) (Eq.symm (e12473 x y)))) (e16971 (b y x) y z))
theorem e17291 [Identities X] [FlexibleAll X] (x y z u : X) : (a (T x y) z (T y x)) = u → (a x z y) = u :=
  fun h1 => (e13277 z y x u (Eq.trans (e13280 z y x) h1))
theorem e17292 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x y) z (T y x)) = (a (T x y) z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (T x y) z j)) (e1744 y x))) (e13287 (T x y) z y))
theorem e17293 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x y) z y) = (a x z y) :=
  (Eq.symm (e17291 x y z (a (T x y) z y) (e17292 x y z)))
theorem e17294 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x y) z x) = (a y z x) :=
  (e12526 (a (b x y) z x) (a (T y x) z x) (a y z x) (Eq.symm (e17290 y x z)) (e17293 y x z))
theorem e17295 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x y) (b (b x y) x)) = (a y (b x y) x) :=
  (e12526 (a x (b x y) (b (b x y) x)) (a (b x y) (b x y) x) (a y (b x y) x) (e17171 x (b x y)) (e17294 x y (b x y)))
theorem e17296 [Identities X] [FlexibleAll X] (x y : X) : (a x (b x y) ((b y x)*x)) = (a y (b x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x y) j)) (e17289 x y))) (e17295 x y))
theorem e17297 [Identities X] [FlexibleAll X] (x y : X) : (b x (L x (b y x) y)) = (a y (b x y) x) :=
  (e12526 (b x (L x (b y x) y)) (a x (b x y) ((b y x)*x)) (a y (b x y) x) (Eq.symm (e17288 x y)) (e17296 x y))
theorem e17298 [Identities X] [FlexibleAll X] (x y : X) : (b x (L x (b (y*x) x) (y*x))) = (a (y*x) (T y x) x) :=
  (Eq.trans (e17297 x (y*x)) (congrArg (fun j : X => (a (y*x) j x)) (Eq.symm (e13 y x))))
theorem e17299 [Identities X] [FlexibleAll X] (x y : X) : (b x (L x (b x (b y x)) (y*x))) = (a (y*x) (T y x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (L x j (y*x)))) (e12765 y x))) (e17298 x y))
theorem e17300 [Identities X] (x y z : X) : (R x (T y z) (T z y)) = (R x (T y z) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (T y z) j)) (e1744 z y))) (e4283 x (T y z) z))
theorem e17301 [Identities X] (x y z : X) : (s ((x*(T y z))*(T z y)) (y*z)) = (R x (T y z) (T z y)) :=
  (Eq.symm (Eq.trans (e48 x (T y z) (T z y)) (congrArg (fun j : X => (s ((x*(T y z))*(T z y)) j)) (e1743 y z))))
theorem e17302 [Identities X] (x y z : X) : (s ((x*y)*z) (y*z)) = (R x (T y z) (T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (y*z))) (e2752 x y z))) (e17301 x y z))
theorem e17303 [Identities X] (x y z : X) : (R x (T y z) (T z y)) = (R x y z) :=
  (Eq.symm (e13427 x y z (R x (T y z) (T z y)) (e17302 x y z)))
theorem e17304 [Identities X] (x y z : X) : (R x (T y z) z) = (R x y z) :=
  (e12526 (R x (T y z) z) (R x (T y z) (T z y)) (R x y z) (Eq.symm (e17300 x y z)) (e17303 x y z))
theorem e17305 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (R x (T y z) z)) x (T (y*z) z)) = (a x (T y z) z) :=
  (Eq.symm (Eq.trans (e13151 x (T y z) z) (congrArg (fun j : X => (L (b x (R x (T y z) z)) x j)) (Eq.symm (e12921 y z)))))
theorem e17306 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (R x y z)) x (T (y*z) z)) = (a x (T y z) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x j) x (T (y*z) z))) (e17304 x y z))) (e17305 x y z))
theorem e17307 [Identities X] (x y z : X) : (b (x*y) ((R z x y)*(T (x*y) z))) = (R z x y) :=
  (e117 (x*y) (R z x y) ((R z x y)*(T (x*y) z)) (Eq.symm (e10892 z x y)))
theorem e17308 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (T ((R z x y)*(x*y)) z)) = (R z x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) j)) (Eq.symm (e16912 z x y (x*y))))) (e17307 x y z))
theorem e17309 [Identities X] [FlexibleAll X] (x y z : X) : (R x y z) = (b (y*z) (T ((x*y)*z) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (y*z) (T j x))) (e72 x y z))) (e17308 y z x)))
theorem e17310 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L x y z) u (K y z)) = (L x y (T z u)) :=
  (Eq.symm (e16788 x y z u (L (L x y z) u (K y z)) (e15516 (L x y z) y z u)))
theorem e17311 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b (x*y) z) u (K y x)) = (L (b y (b x z)) y (T x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u (K y x))) (e212 y x z))) (e17310 (b y (b x z)) y x u))
theorem e17312 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (b (y*z) (T ((x*y)*z) x))) x (T (y*z) u)) = (L (a x y z) u (K x (y*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u (K x (y*z)))) (Eq.symm (e13275 x y z)))) (e17311 (y*z) x (T ((x*y)*z) x) u)))
theorem e17313 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (R x y z)) x (y*z)) = u → (a x y z) = u :=
  fun h1 => (e12679 x y z u (Eq.trans (e13150 x y z (y*z)) h1))
theorem e17314 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (a x y z) u x) = w → (a x y z) = w :=
  fun h1 => (e17313 x y z w (Eq.trans (Eq.symm (e13153 x y z u)) h1))
theorem e17315 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (a x y z) u (K x w)) = (a x y z) :=
  (Eq.symm (e17314 x y z (K u w) (L (a x y z) u (K x w)) (e16824 (a x y z) u w x)))
theorem e17316 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (b (y*z) (T ((x*y)*z) x))) x (T (y*z) u)) = (a x y z) :=
  (e12526 (L (b x (b (y*z) (T ((x*y)*z) x))) x (T (y*z) u)) (L (a x y z) u (K x (y*z))) (a x y z) (e17312 x y z u) (e17315 x y z u (y*z)))
theorem e17317 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (R x y z)) x (T (y*z) u)) = (a x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x j) x (T (y*z) u))) (Eq.symm (e17309 x y z)))) (e17316 x y z u))
theorem e17318 [Identities X] [FlexibleAll X] (x y z : X) : (a x (T y z) z) = (a x y z) :=
  (e12526 (a x (T y z) z) (L (b x (R x y z)) x (T (y*z) z)) (a x y z) (Eq.symm (e17306 x y z)) (e17317 x y z z))
theorem e17319 [Identities X] [FlexibleAll X] (x y : X) : (b x (L x (b x (b y x)) (y*x))) = (a (y*x) y x) :=
  (e12526 (b x (L x (b x (b y x)) (y*x))) (a (y*x) (T y x) x) (a (y*x) y x) (e17299 x y) (e17318 (y*x) y x))
theorem e17320 [Identities X] [FlexibleAll X] (x y : X) : (b (a (x*y) (b y (b x y)) y) (1:X)) = (a (x*y) x y) :=
  (e12526 (b (a (x*y) (b y (b x y)) y) (1:X)) (b y (L y (b y (b x y)) (x*y))) (a (x*y) x y) (e17286 x y) (e17319 y x))
theorem e17321 [Identities X] [FlexibleAll X] (x y : X) : (b (a x (b y (b x y)) y) (1:X)) = (a (x*y) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e16971 x y (b y (b x y))))) (e17320 x y))
theorem e17322 [Identities X] [FlexibleAll X] (x y : X) : (b (x*(b y (s y x))) (1:X)) = (a (x*y) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e17276 x y))) (e17321 x y))
theorem e17323 [Identities X] [FlexibleAll X] (x y : X) : (b x (b (b y (s y x)) (1:X))) = (a (x*y) x y) :=
  (e12526 (b x (b (b y (s y x)) (1:X))) (b (x*(b y (s y x))) (1:X)) (a (x*y) x y) (Eq.symm (e17235 x y)) (e17322 x y))
theorem e17324 [Identities X] [FlexibleAll X] (x y : X) : (b x (b (b y (s y x)) (1:X))) = (a x x y) :=
  (Eq.symm (e12439 (a x x y) (a (x*y) x y) (b x (b (b y (s y x)) (1:X))) (Eq.symm (e16971 x y x)) (e17323 x y)))
theorem e17325 [Identities X] [FlexibleAll X] (x y : X) : (b x (L x (b x (1:X)) (b y (1:X)))) = (a x x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (Eq.symm (e17220 x y)))) (e17324 x y))
theorem e17326 [Identities X] [FlexibleAll X] (x y : X) : (L x (b x (1:X)) (b y (1:X))) = (L x x y) :=
  (Eq.symm (e13252 x (L x x y) (a x x y) (L x (b x (1:X)) (b y (1:X))) (e17218 x y) (e17325 x y)))
theorem e17327 [Identities X] (x y z u w : X) : (L (L (b x y) z u) x w) = (L (b (w*x) (w*y)) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e209 x y w))) (e190 (b x y) x w z u)))
theorem e17328 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b (x*y) (x*(L y z u))) w y) = (L (b y (L y z u)) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e17007 y z u w))) (e17327 y (L y z u) w y x)))
theorem e17329 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b x ((s x y)*(L y z u))) w y) = (L (b y (L y z u)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j w y)) (e16961 x y z u))) (e17328 x y z u w))
theorem e17330 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (s x y)) z y) = (L (b y (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z y)) (e12728 y x))) (e12714 y y x z))
theorem e17331 [Identities X] [FlexibleAll X] (x y z u w : X) : (L ((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u)) w y) = ((L (b y (1:X)) y x)*(L (b (L (b x (s x y)) w y) (1:X)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (L (b x (s x y)) w y) (1:X)) z u))) (e17330 x y w))) (e226 (b x (s x y)) w y z u)))
theorem e17332 [Identities X] [FlexibleAll X] (x y z u w : X) : (L ((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u)) w y) = ((L (b y (1:X)) y x)*(L (b (L (b y (1:X)) y x) (1:X)) z u)) :=
  (Eq.trans (e17331 x y z u w) (congrArg (fun j : X => ((L (b y (1:X)) y x)*(L (b j (1:X)) z u))) (e17330 x y w)))
theorem e17333 [Identities X] [FlexibleAll X] (x y z u w : X) : (L ((b x (s x y))*(L (b (b x (s x y)) (1:X)) z u)) w y) = ((L (b y (1:X)) y x)*(L (L y (b y (1:X)) (b x (1:X))) z u)) :=
  (Eq.trans (e17332 x y z u w) (congrArg (fun j : X => ((L (b y (1:X)) y x)*(L j z u))) (Eq.symm (e17219 y x))))
theorem e17334 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b x ((s x y)*(L (b (s x y) x) z u))) w y) = ((L (b y (1:X)) y x)*(L (L y (b y (1:X)) (b x (1:X))) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j w y)) (e220 x (s x y) z u))) (e17333 x y z u w))
theorem e17335 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b x ((s x y)*(L y z u))) w y) = ((L (b y (1:X)) y x)*(L (L y (b y (1:X)) (b x (1:X))) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x ((s x y)*(L j z u))) w y)) (e97 x y))) (e17334 x y z u w))
theorem e17336 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (b x (1:X)) x y)*(L (L x (b x (1:X)) (b y (1:X))) z u)) = (L (b x (L x z u)) x y) :=
  (Eq.symm (e12526 (L (b x (L x z u)) x y) (L (b y ((s y x)*(L x z u))) (1:X) x) ((L (b x (1:X)) x y)*(L (L x (b x (1:X)) (b y (1:X))) z u)) (Eq.symm (e17329 y x z u (1:X))) (e17335 y x z u (1:X))))
theorem e17337 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (b x (1:X)) x y)*(L (L x x y) z u)) = (L (b x (L x z u)) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (b x (1:X)) x y)*(L j z u))) (e17326 x y))) (e17336 x y z u))
theorem e17338 [Identities X] [FlexibleAll X] (x y : X) : (L x (b x (1:X)) y) = (L x x (b y (1:X))) :=
  (e12526 (L x (b x (1:X)) y) (L x (b x (1:X)) (b (b y (1:X)) (1:X))) (L x x (b y (1:X))) (Eq.symm (e1803 x (b x (1:X)) y)) (e17326 x (b y (1:X))))
theorem e17339 [Identities X] [FlexibleAll X] (x y : X) : (R x (b x (1:X)) y) = (L x x (b y (1:X))) :=
  (e12526 (R x (b x (1:X)) y) (L x (b x (1:X)) y) (L x x (b y (1:X))) (e13137 x y) (e17338 x y))
theorem e17340 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (1:X)) y (L x z u)) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (1:X)) y (L j z u))) (e12437 x))) (e17224 (b x (1:X)) y z u))
theorem e17341 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L (b x (1:X)) y z) x u) = (L (b u (s u x)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e12728 x u))) (e190 (b x (1:X)) x u y z)))
theorem e17342 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b x (s x y)) z (L y u w)) = (L (b y (1:X)) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e17340 y z u w))) (e17341 y z (L y u w) x)))
theorem e17343 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((L x y z)*u) x) = ((L x y z)*(s u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((L x y z)*u) j)) (e13094 x (s u x) y z))) (e1577 (L x y z) u x))
theorem e17344 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((L x y z)*u) ((L x y z)*(s u x))) = (L (b x (1:X)) x ((L x y z)*u)) :=
  (Eq.symm (Eq.trans (e12728 x ((L x y z)*u)) (congrArg (fun j : X => (b ((L x y z)*u) j)) (e17343 x y z u))))
theorem e17345 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (s x y)) x (L y z u)) = (L (b y (1:X)) y ((L y z u)*x)) :=
  (e12500 (L y z u) x (s x y) (L (b y (1:X)) y ((L y z u)*x)) (e17344 y z u x))
theorem e17346 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (1:X)) x ((L x y z)*u)) = (L (b x (1:X)) x u) :=
  (Eq.symm (e12526 (L (b x (1:X)) x u) (L (b u (s u x)) u (L x y z)) (L (b x (1:X)) x ((L x y z)*u)) (Eq.symm (e17342 u x u y z)) (e17345 u x y z)))
theorem e17347 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (1:X)) x (b (L x y z) u)) = (L (b x (1:X)) x u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (1:X)) x j)) (e3 (L x y z) u))) (e17346 x y z (b (L x y z) u))))
theorem e17348 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((L (b x (1:X)) x y)*(L (b (L (b x (1:X)) x (b (L x z u) y)) (1:X)) w v5)) = (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) w v5)) x (b (L x z u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (L (b x (1:X)) x (b (L x z u) y)) (1:X)) w v5))) (e17347 x z u y))) (e226 (b x (1:X)) x (b (L x z u) y) w v5))
theorem e17349 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) x (b (L x u w) v5)) = ((L (b x (1:X)) x v5)*(L (b (L (b x (1:X)) x v5) (1:X)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (b x (1:X)) x v5)*(L (b j (1:X)) y z))) (e17347 x u w v5))) (e17348 x v5 u w y z)))
theorem e17350 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) x (b (L x u w) v5)) = ((L (b x (1:X)) x v5)*(L (R x (b x (1:X)) (b v5 (1:X))) y z)) :=
  (Eq.trans (e17349 x y z u w v5) (congrArg (fun j : X => ((L (b x (1:X)) x v5)*(L j y z))) (Eq.symm (e13119 x x v5))))
theorem e17351 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) x (b (L x u w) v5)) = ((L (b x (1:X)) x v5)*(L (L x x (b (b v5 (1:X)) (1:X))) y z)) :=
  (Eq.trans (e17350 x y z u w v5) (congrArg (fun j : X => ((L (b x (1:X)) x v5)*(L j y z))) (e17339 x (b v5 (1:X)))))
theorem e17352 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) x (b (L x u w) v5)) = ((L (b x (1:X)) x v5)*(L (L x x v5) y z)) :=
  (Eq.trans (e17351 x y z u w v5) (congrArg (fun j : X => ((L (b x (1:X)) x v5)*(L (L x x j) y z))) (e12437 v5)))
theorem e17353 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) x (b (L x u w) v5)) = (L (b x (L x y z)) x v5) :=
  (Eq.symm (e12439 (L (b x (L x y z)) x v5) ((L (b x (1:X)) x v5)*(L (L x x v5) y z)) (L ((b x (1:X))*(L (b (b x (1:X)) (1:X)) y z)) x (b (L x u w) v5)) (Eq.symm (e17337 x v5 y z)) (e17352 x y z u w v5)))
theorem e17354 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (b x (L x y z)) x (b (L x u w) v5)) = (L (b x (L x y z)) x v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x (b (L x u w) v5))) (e291 x y z))) (e17353 x y z u w v5))
theorem e17355 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (L (b y (L y z u)) y x)) = ((s x (L y z u))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e17354 y z u z u x))) (e12547 x y (L y z u)))
theorem e17356 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (x*(L (b y (L y z u)) y x))) = (s ((s x (L y z u))*y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e17355 x y z u))) (e12923 x (L (b y (L y z u)) y x))))
theorem e17357 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((s x (L y z u))*y) x) = (s x ((s x y)*(L y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e16963 x y z u))) (e17356 x y z u)))
theorem e17358 [Identities X] [FlexibleAll X] (x y z : X) : (s ((s (x*y) (L z y x))*z) (x*y)) = (s (x*y) (s (x*(y*z)) z)) :=
  (Eq.trans (e17357 (x*y) z y x) (congrArg (fun j : X => (s (x*y) j)) (e5354 x y z)))
theorem e17359 [Identities X] [FlexibleAll X] (x y z : X) : (s ((x*y)*(a x y z)) (x*y)) = (s (x*y) (s (x*(y*z)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*y))) (e16956 x y z))) (e17358 x y z))
theorem e17360 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (s (x*(y*z)) z)) = ((x*y)*(s (a x y z) (x*y))) :=
  (Eq.symm (e16882 (x*y) (a x y z) (s (x*y) (s (x*(y*z)) z)) (e17359 x y z)))
theorem e17361 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (s (x*(y*z)) z)) = ((x*y)*(b (x*y) (a x y z))) :=
  (Eq.trans (e17360 x y z) (congrArg (fun j : X => ((x*y)*j)) (e16881 x y z)))
theorem e17362 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (s (x*y) (s (x*(y*z)) z)) :=
  (e12439 (a x y z) ((x*y)*(b (x*y) (a x y z))) (s (x*y) (s (x*(y*z)) z)) (Eq.symm (e3 (x*y) (a x y z))) (e17361 x y z))
theorem e17363 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x y z) (x*y)) = (s (x*(y*z)) z) :=
  (e12519 (x*y) (s (x*(y*z)) z) (a x y z) (Eq.symm (e17362 x y z)))
theorem e17364 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (a y z u) x)) = (L x (K u y) z) :=
  (e12439 (T x (b (a y z u) x)) (T x (a u z y)) (L x (K u y) z) (e12604 x y z u) (e16822 x u y z))
theorem e17365 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (s (x*(y*z)) z)) = (L (x*y) (K z x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*y) j)) (e17363 x y z))) (e17364 (x*y) x y z))
theorem e17366 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (s (x*(y*z)) z)) = (x*y) :=
  (Eq.symm (e12439 (x*y) (L (x*y) (K z x) y) (T (x*y) (s (x*(y*z)) z)) (Eq.symm (e16876 x y z)) (e17365 x y z)))
theorem e17367 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (s (x*(y*z)) z)) = (b (s (x*(y*z)) z) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s (x*(y*z)) z))) (e17366 x y z))) (e12875 (x*y) (s (x*(y*z)) z)))
theorem e17368 [Identities X] [FlexibleAll X] (x y z : X) : (b (s ((R x y z)*(y*z)) z) ((R x y z)*y)) = (s ((R x y z)*y) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((R x y z)*y) j)) (e2090 x y z))) (e17367 (R x y z) y z)))
theorem e17369 [Identities X] [FlexibleAll X] (x y z : X) : (b (s ((R x y z)*(y*z)) z) ((R x y z)*y)) = (b y ((s y x)*(R x y z))) :=
  (Eq.symm (e12439 (b y ((s y x)*(R x y z))) (s ((R x y z)*y) (x*y)) (b (s ((R x y z)*(y*z)) z) ((R x y z)*y)) (Eq.symm (e16868 x y z y)) (e17368 x y z)))
theorem e17370 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) ((R x y z)*y)) = (b y ((s y x)*(R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((R x y z)*y))) (e2090 x y z))) (e17369 x y z))
theorem e17371 [Identities X] [FlexibleAll X] (x y z : X) : ((R x y z)*(b x y)) = ((s y x)*(R x y z)) :=
  (e16862 x y y z ((s y x)*(R x y z)) (e17370 x y z))
theorem e17372 [Identities X] [FlexibleAll X] (x y z : X) : (x*((s y x)*(R x y z))) = ((R x y z)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e17371 x y z))) (e6107 x y z y))
theorem e17373 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*((s z x)*(R x z u))) = ((K x y)*((R x z u)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e17372 x z u))) (e2577 x y ((s z x)*(R x z u)))))
theorem e17374 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x y)*(R (T x y) z u)) = ((R x z u)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*(R j z u))) (e12459 x y))) (e56 (b x y) x z u))
theorem e17375 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*((s y (T x y))*(R (T x y) y z))) = (T ((R x y z)*y) y) :=
  (Eq.symm (e12439 (T ((R x y z)*y) y) ((R (T x y) y z)*y) ((T x y)*((s y (T x y))*(R (T x y) y z))) (e16849 x y z y) (e17372 (T x y) y z)))
theorem e17376 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*((b x y)*(R (T x y) y z))) = (T ((R x y z)*y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(j*(R (T x y) y z)))) (e12756 y x))) (e17375 x y z))
theorem e17377 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*((R x y z)*(b x y))) = (T ((R x y z)*y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e17374 x y y z))) (e17376 x y z))
theorem e17378 [Identities X] [FlexibleAll X] (x y z : X) : ((T x y)*((s y x)*(R x y z))) = (T ((R x y z)*y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e17371 x y z))) (e17377 x y z))
theorem e17379 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*((R x y z)*y)) = (T ((R x y z)*y) y) :=
  (e12526 ((K x y)*((R x y z)*y)) ((T x y)*((s y x)*(R x y z))) (T ((R x y z)*y) y) (Eq.symm (e17373 x y y z)) (e17378 x y z))
theorem e17380 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (L x y z)) x (z*y)) = (b (z*y) (s (z*(y*x)) x)) :=
  (Eq.trans (e16962 x y z (z*y)) (congrArg (fun j : X => (b (z*y) j)) (e5354 z y x)))
theorem e17381 [Identities X] [FlexibleAll X] (x y z : X) : (b ((x*y)*z) (x*(y*z))) = (b (x*y) (s (x*(y*z)) z)) :=
  (e12526 (b ((x*y)*z) (x*(y*z))) (L (b z (L z y x)) z (x*y)) (b (x*y) (s (x*(y*z)) z)) (Eq.symm (e9687 z z y x)) (e17380 z y x))
theorem e17382 [Identities X] [FlexibleAll X] (x y z : X) : (s (b (a x y z) ((x*y)*z)) ((x*y)*z)) = (b ((x*y)*z) (x*(y*z))) :=
  (Eq.trans (e13024 (a x y z) ((x*y)*z)) (congrArg (fun j : X => (b ((x*y)*z) j)) (e4623 x y z)))
theorem e17383 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*(y*z)) ((x*y)*z)) = (b ((x*y)*z) (x*(y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((x*y)*z))) (e12676 x y z))) (e17382 x y z))
theorem e17384 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*(y*z)) ((x*y)*z)) = (b (x*y) (s (x*(y*z)) z)) :=
  (Eq.symm (e12439 (b (x*y) (s (x*(y*z)) z)) (b ((x*y)*z) (x*(y*z))) (s (x*(y*z)) ((x*y)*z)) (Eq.symm (e17381 x y z)) (e17383 x y z)))

end AimBound.Cert
