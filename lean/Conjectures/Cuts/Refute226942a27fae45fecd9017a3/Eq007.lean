import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq006

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:4155. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e3826 [Identities X] (x y : X) : (K x (b x (T (x*y) y))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3810 x y))) (e3825 x (T (x*y) y))))
theorem e3827 [Identities X] (x y z : X) : ((s ((x*y)*z) (x*z))*x) = (x*(R y x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e135 y x z)))) (e23 x (s ((x*y)*z) (x*z)))))
theorem e3828 [Identities X] (x y : X) : ((b x (T (x*y) y))*x) = (x*(R y x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e3803 x y))) (e3827 x y y))
theorem e3829 [Identities X] (x y : X) : (b (x*(R y x y)) (T (x*y) y)) = (K x (b x (T (x*y) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T (x*y) y))) (e3828 x y))) (e1528 x (T (x*y) y)))
theorem e3830 [Identities X] (x y : X) : (K x y) = (b (x*(R y x y)) (T (x*y) y)) :=
  (Eq.symm (Eq.trans (e3829 x y) (e3826 x y)))
theorem e3831 [Identities X] (x y : X) : (K x y) = (b (T (y*x) y) (T (x*y) y)) :=
  (Eq.trans (e3830 x y) (congrArg (fun j : X => (b j (T (x*y) y))) (e2315 x y)))
theorem e3832 [Identities X] (x y : X) : (b (T x y) (T ((b y x)*y) y)) = (K (b y (T x y)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e364 y x))) (e3278 (T x y) y))
theorem e3833 [Identities X] (x y : X) : (b (T (x*y) x) (T (y*x) x)) = (K (b x (T (x*y) x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T (x*y) x) (T (j*x) x))) (e9 x y))) (e3832 (x*y) x))
theorem e3834 [Identities X] (x y : X) : (K (b x (T (x*y) x)) x) = (K y x) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e3831 y x))) (e3833 x y)))
theorem e3835 [Identities X] (x y : X) : (K (b x (T y x)) x) = (K (b x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (T j x)) x)) (e3 x y))) (e3834 x (b x y)))
theorem e3836 [Identities X] (x y : X) : (b (T x y) y) = (b x (T y x)) :=
  (Eq.symm (e117 x (b (T x y) y) (T y x) (e3799 x y)))
theorem e3837 [Identities X] (x y : X) : (b (T x y) ((b (T y x) x)*y)) = (K (b y (T x y)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) (j*y))) (Eq.symm (e3836 y x)))) (e725 (T x y) y))
theorem e3838 [Identities X] (x y : X) : (b (T x y) ((b (T y x) x)*y)) = (K (b y x) y) :=
  (Eq.trans (e3837 x y) (e3835 y x))
theorem e3839 [Identities X] (x y : X) : ((T x y)*(K (b y x) y)) = ((b (T y x) x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e3838 x y))) (e3 (T x y) ((b (T y x) x)*y)))
theorem e3840 [Identities X] (x y z : X) : ((s x (b (b y z) z))*y) = (x*(K (b y z) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x j)*y)) (e145 y z))) (e2709 x y (b y z)))
theorem e3841 [Identities X] (x y : X) : (s (T x y) (b (b y x) x)) = (b (T y x) x) :=
  (e16 (b (T y x) x) y ((T x y)*(K (b y x) y)) (s (T x y) (b (b y x) x)) (Eq.symm (e3839 x y)) (e3840 (T x y) y x))
theorem e3842 [Identities X] (x y : X) : ((b (T x y) y)*(b (b x y) y)) = (T y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b x y) y))) (e3841 y x))) (e17 (T y x) (b (b x y) y)))
theorem e3843 [Identities X] (x y z : X) : (K (b (T x y) z) x) = (K (b x z) x) :=
  (e2 z (K (b x z) x) ((b x z)*x) (K (b (T x y) z) x) (e7 z x) (e2710 z x y))
theorem e3844 [Identities X] (x y z : X) : (T (x*(K (b (T x y) z) x)) y) = (s z (s z (T x y))) :=
  (e16 (s z (s z (T x y))) (b (T x y) z) ((b (T x y) z)*(T x y)) (T (x*(K (b (T x y) z) x)) y) (e2246 z (T x y)) (e2788 x (b (T x y) z) y))
theorem e3845 [Identities X] (x y z : X) : (T (x*(K (b x y) x)) z) = (s y (s y (T x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) z)) (e3843 x z y))) (e3844 x z y))
theorem e3846 [Identities X] (x y z : X) : (s x (s x (T y z))) = (T (s x (s x y)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (Eq.symm (e2236 x y)))) (e3845 y x z)))
theorem e3847 [Identities X] (x y z : X) : (b (T (s x (s x y)) z) x) = (s x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e3846 x y z))) (e97 x (s x (T y z))))
theorem e3848 [Identities X] (x y z : X) : (s x (T (b (b y x) x) z)) = (b (T y z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j z) x)) (e815 x x y))) (e3847 x (b (b y x) x) z)))
theorem e3849 [Identities X] (x y z : X) : (s x (T (T y (b y x)) z)) = (b (T y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (T j z))) (Eq.symm (e145 y x)))) (e3848 x y z))
theorem e3850 [Identities X] (x y : X) : ((x*(s y x))*x) = (y*(T x (s y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x (s y x)))) (e17 y x))) (e139 (s y x) x)))
theorem e3851 [Identities X] (x y : X) : ((x*(s y x))*x) = (y*(b (b x y) y)) :=
  (Eq.trans (e3850 x y) (congrArg (fun j : X => (y*j)) (e2239 x y)))
theorem e3852 [Identities X] (x y : X) : (T (x*(s y x)) x) = (b x (y*(b (b x y) y))) :=
  (Eq.trans (e13 (x*(s y x)) x) (congrArg (fun j : X => (b x j)) (e3851 x y)))
theorem e3853 [Identities X] (x y : X) : ((b x (T (x*y) y))*x) = (T (y*x) y) :=
  (Eq.trans (e3828 x y) (e2315 x y))
theorem e3854 [Identities X] (x y : X) : ((b (s x y) (T ((s x y)*y) y))*(s x y)) = (b y (x*(b (b y x) x))) :=
  (Eq.trans (e3853 (s x y) y) (e3852 y x))
theorem e3855 [Identities X] (x y : X) : ((b (s x y) (T x y))*(s x y)) = (b y (x*(b (b y x) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (s x y) (T j y))*(s x y))) (e17 x y))) (e3854 x y))
theorem e3856 [Identities X] (x y : X) : (b x (y*(b (b x y) y))) = ((s (y*x) y)*(s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s y x))) (e3802 y x))) (e3855 y x)))
theorem e3857 [Identities X] (x y : X) : (T (x*(s y x)) x) = (x*(s y (T x y))) :=
  (Eq.trans (e740 x y) (congrArg (fun j : X => (x*j)) (e2551 y x)))
theorem e3858 [Identities X] (x y : X) : (b x (y*(b (b x y) y))) = (x*(s y (T x y))) :=
  (Eq.trans (Eq.symm (e3852 x y)) (e3857 x y))
theorem e3859 [Identities X] (x y : X) : ((s (x*y) x)*(s x y)) = (y*(s x (T y x))) :=
  (Eq.trans (Eq.symm (e3856 y x)) (e3858 y x))
theorem e3860 [Identities X] (x y : X) : ((b x y)*(s y (T (b x y) y))) = ((s (y*(b x y)) y)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (y*(b x y)) y)*j)) (e165 y x))) (e3859 y (b x y))))
theorem e3861 [Identities X] (x y : X) : ((b (b x y) y)*(s y (T (T x (b x y)) y))) = ((s (y*(b (b x y) y)) y)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b x y) y)*(s y (T j y)))) (Eq.symm (e145 x y)))) (e3860 (b x y) y))
theorem e3862 (x y z : X) : (R x (b x y) (b (b x y) z)) = (s (y*(b (b x y) z)) z) :=
  (Eq.trans (e1386 x y (b (b x y) z)) (congrArg (fun j : X => (s (y*(b (b x y) z)) j)) (e3 (b x y) z)))
theorem e3863 [Identities X] (x y z : X) : ((R x y (b y z))*(b x z)) = (b x ((x*y)*(b y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e639 x y z))) (e1355 x y (b y z) z)))
theorem e3864 [Identities X] (x y z : X) : (b x ((x*(b x y))*(b (b x y) z))) = ((s (y*(b (b x y) z)) z)*(b x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x z))) (e3862 x y z))) (e3863 x (b x y) z)))
theorem e3865 [Identities X] (x y z : X) : ((s (x*(b (b y x) z)) z)*(b y z)) = (b y (x*(b (b y x) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y (j*(b (b y x) z)))) (e3 y x))) (e3864 y x z)))
theorem e3866 [Identities X] (x y : X) : ((b (b x y) y)*(s y (T (T x (b x y)) y))) = (b x (y*(b (b x y) y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3861 x y))) (e3865 y x y))
theorem e3867 [Identities X] (x y : X) : ((b (b x y) y)*(s y (T (T x (b x y)) y))) = (x*(s y (T x y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3866 x y))) (e3858 x y))
theorem e3868 [Identities X] (x y : X) : ((b (b x y) y)*(b (T x y) y)) = (x*(s y (T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (b x y) y)*j)) (e3849 y x y))) (e3867 x y))
theorem e3869 [Identities X] (x y : X) : (T (s ((b (T x y) y)*(b (b x y) y)) (b (T x y) y)) (x*(s y (T x y)))) = (L (b (b x y) y) (b (T x y) y) (b (b x y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s ((b (T x y) y)*(b (b x y) y)) (b (T x y) y)) j)) (e3868 x y))) (e176 (b (T x y) y) (b (b x y) y)))
theorem e3870 [Identities X] (x y : X) : (T (s (T x y) (b (T y x) x)) (y*(s x (T y x)))) = (L (b (b y x) x) (b (T y x) x) (b (b y x) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s j (b (T y x) x)) (y*(s x (T y x))))) (e3842 y x))) (e3869 y x))
theorem e3871 [Identities X] (x y : X) : (L (b (b x y) y) (b (T x y) y) (b (b x y) y)) = (T x (x*(s y (T x y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*(s y (T x y))))) (e3800 y x))) (e3870 y x)))
theorem e3872 [Identities X] (x y : X) : (T x (x*(s y (T x y)))) = (T x (x*(s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e3857 x y))) (e1744 x (x*(s y x))))
theorem e3873 [Identities X] (x y : X) : (T x (x*(s y x))) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e17 y x))) (e2674 x (s y x))))
theorem e3874 [Identities X] (x y : X) : (T x (x*(s y (T x y)))) = (T x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e3872 x y))) (e3873 x y))
theorem e3875 [Identities X] (x y : X) : (L (b (b x y) y) (b (T x y) y) (b (b x y) y)) = (T x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e3871 x y))) (e3874 x y))
theorem e3876 (x y z : X) : ((x*(y*z))*(K (L z y x) (x*y))) = ((L z y x)*(x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (L z y x) (x*y)))) (e37 x y z))) (e6 (x*y) (L z y x)))
theorem e3877 [Identities X] (x y z u w : X) : (T x (y*(L (K x z) u w))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e2964 x z u w))) (e2651 x y (b (L (s (1:X) z) u w) (1:X))))
theorem e3878 [Identities X] (x y z u w : X) : (T x (y*(K (L x z u) w))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e2510 x w z u))) (e3877 x y w (z*x) u))
theorem e3879 [Identities X] (x y z : X) : (T x ((L x y z)*(z*y))) = (T x (z*(y*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e3876 z y x))) (e3878 x (z*(y*x)) y z (z*y)))
theorem e3880 [Identities X] (x y z : X) : (R x y (K z x)) = x :=
  (e830 x y (K z x) x (e2770 x y z))
theorem e3881 [Identities X] (x y z u : X) : (R x y (K z (T x u))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (e2562 z u x))) (e3880 x y (T z u)))
theorem e3882 [Identities X] (x y z u w v5 : X) : (((L x y z)*u)*(K w (T x v5))) = ((L x y z)*(u*(K w (T x v5)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j y z)*(u*(K w (T x v5))))) (e3881 x u w v5))) (e169 x u (K w (T x v5)) y z)))
theorem e3883 [Identities X] (x y z u w v5 : X) : (L (K x (T y z)) u (L y w v5)) = (K x (T y z)) :=
  (e230 (L y w v5) u (K x (T y z)) (K x (T y z)) (e3882 y w v5 u x z))
theorem e3884 [Identities X] (x y z u : X) : (x*((L x y z)*(b x u))) = ((L x y z)*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (e3 x u))) (e625 x y z (b x u))))
theorem e3885 [Identities X] (x y z u : X) : (b ((L x y z)*(b x u)) ((L x y z)*u)) = (T x ((L x y z)*(b x u))) :=
  (Eq.symm (Eq.trans (e13 x ((L x y z)*(b x u))) (congrArg (fun j : X => (b ((L x y z)*(b x u)) j)) (e3884 x y z u))))
theorem e3886 [Identities X] (x y z u : X) : (K x (b (y*(b z u)) (y*u))) = (L (K x (T z u)) u y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u y)) (e2839 x z u))) (e2487 x (b z u) u y)))
theorem e3887 [Identities X] (x y z u w : X) : (L (K x (T y z)) z (L y u w)) = (K x (T y ((L y u w)*(b y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3885 y u w z))) (e3886 x (L y u w) y z)))
theorem e3888 [Identities X] (x y z : X) : (K x (T y (y*z))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2558 x y (y*z)))) (e3191 x y z))
theorem e3889 [Identities X] (x y z u w : X) : (K x (T y ((L y z u)*(b y w)))) = (K x (T y ((L y z u)*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e3884 y z u w))) (e3888 x y ((L y z u)*(b y w)))))
theorem e3890 [Identities X] (x y z u w : X) : (L (K x (T y z)) z (L y u w)) = (K x (T y ((L y u w)*z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e3887 x y z u w))) (e3889 x y u w z))
theorem e3891 [Identities X] (x y z u w : X) : (K x (T y ((L y z u)*w))) = (K x (T y w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3883 x y w w z u)) (e3890 x y w z u)))
theorem e3892 [Identities X] (x y z u : X) : (K x (T y (z*(u*y)))) = (K x (T y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3879 y u z))) (e3891 x y u z (z*u)))
theorem e3893 [Identities X] (x y z u : X) : (K x (T (b y z) (u*z))) = (K x (T (b y z) (u*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b y z) (u*j)))) (e3 y z))) (e3892 x (b y z) u y))
theorem e3894 [Identities X] (x y z : X) : (K x (T (b x y) (z*y))) = (K x (T (b x y) z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3893 x x y z))) (e3365 x (b x y) z))
theorem e3895 [Identities X] (x y z u : X) : (((K x (T y (z*u)))*z)*u) = ((z*u)*(R (K x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((z*u)*(R j z u))) (e2594 x y (z*u)))) (e138 z u (K x (T y (z*u))))))
theorem e3896 [Identities X] (x y z : X) : ((x*y)*(R (K z (b z y)) x y)) = (((K z (T (b z y) x))*x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((j*x)*y)) (e3894 z y x))) (e3895 z (b z y) x y)))
theorem e3897 [Identities X] (x y z : X) : ((x*y)*(R (K z (b z y)) x y)) = ((x*(K z (b z y)))*y) :=
  (Eq.trans (e3896 x y z) (congrArg (fun j : X => (j*y)) (e2595 z (b z y) x)))
theorem e3898 [Identities X] (x y z u : X) : ((x*(K y (b y z)))*z) = ((x*z)*u) → (R (K y (b y z)) x z) = u :=
  fun h1 => (e24 (x*z) (R (K y (b y z)) x z) u (Eq.trans (e3897 x z y) h1))
theorem e3899 [Identities X] (x y : X) : (K x (s (x*y) x)) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e53 x y))) (e2801 x (s (x*y) x))))
theorem e3900 [Identities X] (x y : X) : (K (T x y) y) = (K x (s (x*y) x)) :=
  (Eq.trans (Eq.symm (e2731 x y)) (e2733 x y))
theorem e3901 [Identities X] (x y : X) : (K (T x y) y) = (K x y) :=
  (Eq.trans (e3900 x y) (e3899 x y))
theorem e3902 [Identities X] (x y : X) : (K (b (b x y) y) (b x y)) = (K x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b x y))) (e145 x y))) (e3901 x (b x y)))
theorem e3903 [Identities X] (x y z u : X) : ((x*(K (b y z) y))*z) = (u*((b y z)*y)) → (R x (K (b y z) y) z) = u :=
  fun h1 => (e830 x (K (b y z) y) z u (Eq.trans h1 (Eq.symm (congrArg (fun j : X => (u*j)) (e3452 y z)))))
theorem e3904 [Identities X] (x y z : X) : (L ((b x (b (b y (1:X)) z))*x) (b y (1:X)) y) = ((b x (y*z))*x) :=
  (Eq.trans (e2230 x (b (b y (1:X)) z) (b y (1:X)) y) (congrArg (fun j : X => ((b x j)*x)) (e244 y z)))
theorem e3905 [Identities X] (x y z : X) : ((b x (1:X))*((b y (b (b x (1:X)) z))*y)) = (b x ((b y (x*z))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3904 y x z))) (e247 x ((b y (b (b x (1:X)) z))*y))))
theorem e3906 [Identities X] (x y z : X) : (((b x (s y (s (1:X) z)))*x)*(s (1:X) z)) = (s ((b x (y*z))*x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (e1603 x y z))) (e1078 ((b x (s y (s (1:X) z)))*x) z)))
theorem e3907 [Identities X] (x y z : X) : (((b x (s y (s (1:X) z)))*x)*(s (1:X) z)) = (x*(s (T ((b x y)*z) x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e102 z (b x y) x))) (e1190 x (s (1:X) z) y)))
theorem e3908 [Identities X] (x y z : X) : (x*(s (T ((b x y)*z) x) z)) = (s ((b x (y*z))*x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e3906 x y z)) (e3907 x y z)))
theorem e3909 [Identities X] (x y z : X) : (x*(b y (T (y*(b x z)) x))) = (s ((b x (z*y))*x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2042 (b x z) y x))) (e3908 x z y))
theorem e3910 [Identities X] (x y z : X) : (((b x (s y (b z (1:X))))*x)*(b z (1:X))) = (x*(b z (T (z*(b x y)) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e248 z (b x y) x))) (e1190 x (b z (1:X)) y)))
theorem e3911 [Identities X] (x y z : X) : (((b x (s y (b z (1:X))))*x)*(b z (1:X))) = (s ((b x (y*z))*x) z) :=
  (Eq.trans (e3910 x y z) (e3909 x z y))
theorem e3912 [Identities X] (x y z : X) : ((b x (1:X))*((b y (b (b x (1:X)) z))*y)) = (s ((b y (z*x))*y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e3911 y z x)) (e2363 y z (b x (1:X)))))
theorem e3913 [Identities X] (x y z : X) : (s ((b x (y*z))*x) z) = (b z ((b x (z*y))*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3905 z x y)) (e3912 z x y)))
theorem e3914 [Identities X] (x y z : X) : ((s x y)*(T (b (s x y) z) x)) = (s ((b x (z*y))*x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e23 x (b x (z*y))))) (e755 x z y x)))
theorem e3915 [Identities X] (x y z u : X) : (b (x*(s ((b y ((b x z)*u))*y) u)) z) = (K y (b (x*(s y u)) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) z)) (e3914 y u (b x z)))) (e2817 x (s y u) z y))
theorem e3916 [Identities X] (x y z u : X) : (b (x*(b y ((b z (y*(b x u)))*z))) u) = (K z (b (x*(s z y)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) u)) (e3913 z (b x u) y))) (e3915 x z u y))
theorem e3917 [Identities X] (x y z : X) : ((b x y)*(T (b (b x y) z) y)) = (b x ((b y (x*z))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e23 y (b y (x*z))))) (e527 x y z y)))
theorem e3918 [Identities X] (x y z u : X) : (b (x*(b y ((b z (y*(b x u)))*z))) u) = (K z (b (x*(b y z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) u)) (e3917 y z (b x u)))) (e2817 x (b y z) u z))
theorem e3919 [Identities X] (x y z u : X) : (K x (b (y*(s x z)) u)) = (K x (b (y*(b z x)) u)) :=
  (Eq.trans (Eq.symm (e3916 y z x u)) (e3918 y z x u))
theorem e3920 [Identities X] (x y z : X) : (K x (b (y*(s x y)) z)) = (K x (b x z)) :=
  (Eq.trans (e3919 x y y z) (congrArg (fun j : X => (K x (b j z))) (e3 y x)))
theorem e3921 [Identities X] (x y z : X) : (b (x*(s y x)) (y*((K x (b x y))*z))) = (L z (K x (b x y)) y) :=
  (Eq.symm (Eq.trans (e30 z (K x (b x y)) y) (congrArg (fun j : X => (b j (y*((K x (b x y))*z)))) (e3195 y x))))
theorem e3922 [Identities X] (x y z : X) : (L ((K (b x y) x)*z) (K x (b x y)) y) = (b (x*(s y x)) (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(s y x)) (y*j))) (e2615 x (b x y) z))) (e3921 x y ((K (b x y) x)*z))))
theorem e3923 [Identities X] (x y z : X) : (K x (b (y*(s x y)) (x*z))) = (K x ((K (b y x) y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3922 y x z))) (e3543 x ((K (b y x) y)*z) (K y (b y x))))
theorem e3924 [Identities X] (x y z : X) : (K x (b x (x*y))) = (K x ((K (b z x) z)*y)) :=
  (Eq.trans (Eq.symm (e3920 x z (x*y))) (e3923 x z y))
theorem e3925 [Identities X] (x y z : X) : (K x ((K (b y x) y)*z)) = (K x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e9 x z))) (e3924 x z y)))
theorem e3926 [Identities X] (x y : X) : ((K x (s y x))*y) = (x*(s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s y x))*j)) (e17 y x))) (e2881 x (s y x)))
theorem e3927 [Identities X] (x y : X) : ((K x (s y x))*y) = (y*(K x (s y x))) :=
  (Eq.symm (Eq.trans (e3194 y x) (Eq.symm (e3926 x y))))
theorem e3928 [Identities X] (x y : X) : (T x (K y (s x y))) = x :=
  (e25 (K y (s x y)) x x (e3927 y x))
theorem e3929 [Identities X] (x y : X) : (T x (K y (b y x))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e3189 y x))) (e3928 x y))
theorem e3930 [Identities X] (x y z : X) : (K x (T y (K z (b z x)))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e3929 x z))) (e2562 x (K z (b z x)) y)))
theorem e3931 [Identities X] (x y z : X) : (K x ((K (b y x) y)*z)) = (K x (z*(K (b y x) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3616 z (b y x) y))) (e3930 x (z*(K (b y x) y)) y))
theorem e3932 [Identities X] (x y z : X) : (K x (y*(K (b z x) z))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e3925 x z y)) (e3931 x z y)))
theorem e3933 [Identities X] (x y z : X) : ((K x y)*((y*(K (b z x) z))*x)) = (x*(y*(K (b z x) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((y*(K (b z x) z))*x))) (e3932 x y z))) (e2881 x (y*(K (b z x) z))))
theorem e3934 [Identities X] (x y z u : X) : ((K x y)*z) = (x*(y*(K (b u x) u))) → ((y*(K (b u x) u))*x) = z :=
  fun h1 => (e24 (K x y) ((y*(K (b u x) u))*x) z (Eq.trans (e3933 x y u) (Eq.symm h1)))
theorem e3935 [Identities X] (x y : X) : (x*((K y x)*y)) = (y*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2563 y x))) (e23 x y))
theorem e3936 (x y z : X) : (L (T x (b x y)) (b x y) z) = (b (z*(b x y)) (z*y)) :=
  (Eq.trans (e30 (T x (b x y)) (b x y) z) (congrArg (fun j : X => (b (z*(b x y)) (z*j))) (e1157 x y)))
theorem e3937 [Identities X] (x y z : X) : ((T x y)*((K y x)*z)) = (x*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e2523 x y z))) (e1043 x y z))
theorem e3938 [Identities X] (x y z : X) : ((K x (s y z))*(z*(T (b z y) x))) = y :=
  (e2 (T (s y z) x) y ((s y z)*(z*(T (b z y) x))) ((K x (s y z))*(z*(T (b z y) x))) (Eq.symm (e2031 y z x)) (e3937 (s y z) x (z*(T (b z y) x))))
theorem e3939 [Identities X] (x y z u : X) : ((K x (s (y*z) (y*(b u z))))*((y*(b u z))*(T (L (T u (b u z)) (b u z) y) x))) = (y*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s (y*z) (y*(b u z))))*((y*(b u z))*(T j x)))) (Eq.symm (e3936 u z y)))) (e3938 x (y*z) (y*(b u z))))
theorem e3940 [Identities X] (x y z u : X) : ((K x (s (y*z) (y*(b u z))))*(y*((b u z)*(T (T u (b u z)) x)))) = (y*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s (y*z) (y*(b u z))))*j)) (e153 y (b u z) (T u (b u z)) x))) (e3939 x y z u))
theorem e3941 [Identities X] (x y z u : X) : ((K x (s (y*z) (y*(b u z))))*(y*((T u x)*(b u z)))) = (y*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s (y*z) (y*(b u z))))*(y*j))) (e99 (b u z) u x))) (e3940 x y z u))
theorem e3942 [Identities X] (x y z u : X) : ((K x (s (y*z) (y*(b u z))))*(y*((K u x)*z))) = (y*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s (y*z) (y*(b u z))))*(y*j))) (e2768 u x z))) (e3941 x y z u))
theorem e3943 [Identities X] (x y z u : X) : (K x (s (y*z) (y*(b u z)))) = (s (y*z) (y*((K u x)*z))) :=
  (Eq.symm (e19 (K x (s (y*z) (y*(b u z)))) (y*((K u x)*z)) (y*z) (e3942 x y z u)))
theorem e3944 [Identities X] (x y z u : X) : (T (K x y) ((K z x)*u)) = (T (K x y) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (K x y) j)) (e2615 x z u))) (e3613 x y z ((K z x)*u))))
theorem e3945 [Identities X] (x y z u : X) : (K x (T y ((K z x)*u))) = (T (K x y) u) :=
  (Eq.trans (e2558 x y ((K z x)*u)) (e3944 x y z u))
theorem e3946 [Identities X] (x y z u : X) : (K x (T y ((K z x)*u))) = (K x (T y u)) :=
  (Eq.symm (Eq.trans (e2558 x y u) (Eq.symm (e3945 x y z u))))
theorem e3947 [Identities X] (x y z u : X) : (K x (T y (z*(K u x)))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e2933 u z x))) (e3946 x y (T u z) z))
theorem e3948 [Identities X] (x y z u w v5 : X) : (K x (T y (z*(L (K u x) w v5)))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (z*j)))) (e3062 u w v5 x))) (e3947 x y z (s (1:X) (L (s (1:X) u) w v5))))
theorem e3949 [Identities X] (x y z u w : X) : (K x (T y (z*(u*(K w x))))) = (K x (T y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e37 z u (K w x)))) (e3948 x y (z*u) w u z))
theorem e3950 [Identities X] (x y z u w : X) : (K x (T y (z*((K u x)*w)))) = (K x (T y (z*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (z*j)))) (e2884 w u x))) (e3949 x y z w (s w (s w u))))
theorem e3951 [Identities X] (x y z u : X) : ((x*((K y z)*u))*(L (K z (T y u)) u x)) = (x*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*((K y z)*u))*j)) (e3695 x y z u))) (e3 (x*((K y z)*u)) (x*u)))
theorem e3952 [Identities X] (x y z : X) : (s (x*(K y z)) x) = (K y (T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) x)) (e2594 y z x))) (e65 x (K y (T z x))))
theorem e3953 [Identities X] (x y z u w : X) : (s (x*(L (K y z) u w)) x) = (L (K y (T z x)) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (e3952 x y z))) (e79 x (K y z) u w)))
theorem e3954 [Identities X] (x y z u : X) : (L (K x (T (T y z) (u*((K y x)*z)))) z u) = (s (u*z) (u*((K y x)*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (u*((K y x)*z)))) (e3951 u y x z))) (e3953 (u*((K y x)*z)) x (T y z) z u)))
theorem e3955 [Identities X] (x y z u : X) : (L (K x (T (T y z) (u*z))) z u) = (s (u*z) (u*((K y x)*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e3950 x (T y z) u y z))) (e3954 x y z u))
theorem e3956 [Identities X] (x y z : X) : ((K x y)*(K z (K y x))) = (K x (T y z)) :=
  (Eq.trans (e2559 x y z) (Eq.symm (e2558 x y z)))
theorem e3957 [Identities X] (x y z : X) : ((K x y)*(K z (K x y))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e3184 z y x))) (e3956 x y z))
theorem e3958 [Identities X] (x y z : X) : (L (x*(K (y*z) x)) z y) = (s (y*(z*x)) (y*z)) :=
  (Eq.trans (e3131 x (y*z) z y) (congrArg (fun j : X => (s j (y*z))) (e37 y z x)))
theorem e3959 [Identities X] (x y z u : X) : (s (x*(y*(K z u))) (x*y)) = (L (K z (T u (x*y))) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e3957 z u (x*y)))) (e3958 (K z u) x y)))
theorem e3960 [Identities X] (x y z u : X) : (L (K x (T (T y z) (u*z))) z u) = (s (u*((K x y)*z)) (u*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (u*j) (u*z))) (e2557 z x y))) (e3959 u z x (T y z))))
theorem e3961 [Identities X] (x y z : X) : ((b x y)*(T (b (b x y) y) z)) = ((K x z)*y) :=
  (Eq.trans (e459 x y z) (e2768 x z y))
theorem e3962 [Identities X] (x y z u : X) : (s (x*(y*(T (b y z) u))) (x*z)) = (K (s (x*z) (x*y)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*z))) (e257 x y z u))) (e2939 (x*y) (x*z) u))
theorem e3963 [Identities X] (x y z u : X) : (K (s (x*y) (x*(b z y))) u) = (s (x*((K z u)*y)) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (x*y))) (e3961 z y u))) (e3962 x (b z y) y u)))
theorem e3964 [Identities X] (x y z u : X) : (L (K x (T (T y z) (u*z))) z u) = (K (s (u*z) (u*(b x z))) y) :=
  (Eq.symm (Eq.trans (e3963 u z x y) (Eq.symm (e3960 x y z u))))
theorem e3965 [Identities X] (x y z u : X) : (K (s (x*y) (x*(b z y))) u) = (s (x*y) (x*((K u z)*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e3955 z u y x)) (e3964 z u y x)))
theorem e3966 [Identities X] (x y z u : X) : (K (s (x*y) (x*(b z y))) u) = (K z (s (x*y) (x*(b u y)))) :=
  (Eq.trans (e3965 x y z u) (Eq.symm (e3943 z x y u)))
theorem e3967 [Identities X] (x y z u : X) : (K x (s (y*z) (y*(b u z)))) = (s (y*((K x u)*z)) (y*z)) :=
  (Eq.trans (Eq.symm (e3966 y z x u)) (e3963 y z x u))
theorem e3968 [Identities X] (x y z : X) : ((K x y)*(K x (K y z))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (e2558 x y z) (Eq.symm (e2584 x y z))))
theorem e3969 [Identities X] (x y z u : X) : (K x (T y z)) = ((K x y)*u) → (K x (K y z)) = u :=
  fun h1 => (e24 (K x y) (K x (K y z)) u (Eq.trans (e3968 x y z) h1))
theorem e3970 [Identities X] (x y z : X) : ((K x (K y z))*(T x y)) = (T x (T y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2565 x y z))) (e2581 x y z))
theorem e3971 [Identities X] (x y z : X) : ((K x (K y z))*(T z y)) = (T z (T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T z y))) (e2585 z y x))) (e3970 z y x))
theorem e3972 [Identities X] (x y z u : X) : (R (x*(T (b x (1:X)) y)) z u) = (K (b (R x z u) (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e2360 (R x z u) y)) (e1502 x z u y)))
theorem e3973 [Identities X] (x y z u : X) : (R (K (b x (1:X)) y) z u) = (K (b (R x z u) (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z u)) (e2360 x y))) (e3972 x y z u))
theorem e3974 [Identities X] (x y z u : X) : (K (b (R (s (1:X) x) y z) (1:X)) u) = (R (K x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K j u) y z)) (e97 (1:X) x))) (e3973 (s (1:X) x) u y z)))
theorem e3975 [Identities X] (x y z u w : X) : (K x ((R (K y x) z u)*w)) = (K x w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*w))) (e3974 y z u x))) (e2905 x (b (R (s (1:X) y) z u) (1:X)) w))
theorem e3976 [Identities X] (x y z u w : X) : (K x ((K y (R x z u))*w)) = (K x w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (j*w))) (e3472 y x z u))) (e3975 x y (x*z) u w))
theorem e3977 [Identities X] (x y z u w : X) : (K x ((K (R x y z) u)*w)) = (K x w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2615 u (R x y z) w))) (e3976 x u y z ((K (R x y z) u)*w))))
theorem e3978 [Identities X] (x y z u w : X) : (K x (T y (T z (R x u w)))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e3971 (R x u w) z y))) (e3977 x u w (K z y) (T y z)))
theorem e3979 [Identities X] (x y z u w : X) : (K x (T y (s z (R x u w)))) = (K x (T y (b (R x u w) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e43 z (R x u w)))) (e3978 x y (s z (R x u w)) u w)))
theorem e3980 [Identities X] (x y z u w : X) : (K (R (T x y) z u) w) = (K (R x z u) (T w y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (Eq.symm (e55 x y z u)))) (e2562 (R x z u) y w))
theorem e3981 [Identities X] (x y z u w : X) : (K (R x y (R x z u)) (T w (y*(R x z u)))) = (K (T x y) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e2317 x y z u))) (e3980 x (y*(R x z u)) y (R x z u) w)))
theorem e3982 [Identities X] (x y z u w : X) : (K (R x y (R x z u)) (T w (y*(R x z u)))) = (K x (T w y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3981 x y z u w))) (e2562 x y w))
theorem e3983 [Identities X] (x y z u w : X) : (((K x y)*z)*(R x u w)) = ((K x y)*(z*(R x u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*z)*(R j u w))) (e2891 x z y))) (e284 (K x y) z x u w))
theorem e3984 [Identities X] (x y z u w : X) : (R (K x y) z (R x u w)) = (K x y) :=
  (e830 (K x y) z (R x u w) (K x y) (e3983 x y z u w))
theorem e3985 (x y z : X) : (R (R (s (1:X) x) x (b x y)) y z) = (s ((b x y)*z) (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (Eq.symm (e635 x y)))) (e49 (b x y) y z))
theorem e3986 [Identities X] (x y z u w v5 : X) : (K (b (R (R (s (1:X) x) y z) u w) (1:X)) v5) = (R (R (K x v5) y z) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j u w)) (e3974 x y z v5))) (e3973 (R (s (1:X) x) y z) v5 u w)))
theorem e3987 [Identities X] (x y z u : X) : (R (R (K x y) x (b x z)) z u) = (K (b (s ((b x z)*u) (z*u)) (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) y)) (e3985 x z u))) (e3986 x x (b x z) z u y)))
theorem e3988 [Identities X] (x y z u : X) : (K (b (s ((b x y)*z) (y*z)) (1:X)) u) = (R (K x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e3170 x u (b x y)))) (e3987 x u y z)))
theorem e3989 [Identities X] (x y z u : X) : (K (s (x*y) ((b z x)*y)) u) = (R (K z u) x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e3988 z x y u)) (e2940 ((b z x)*y) (x*y) u)))
theorem e3990 [Identities X] (x y z u : X) : (K (R x (b x y) z) u) = (R (K x u) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (Eq.symm (e1386 x y z)))) (e3989 y z x u))
theorem e3991 [Identities X] (x y z u : X) : (R (K x y) (x*z) u) = (K (R x z u) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R x j u) y)) (e9 x z))) (e3990 x (x*z) u y)))
theorem e3992 [Identities X] (x y z u w : X) : (K (R x y (R x z u)) w) = (K x w) :=
  (Eq.symm (Eq.trans (Eq.symm (e3984 x w (x*y) z u)) (e3991 x w y (R x z u))))
theorem e3993 [Identities X] (x y z u w : X) : (K x (T y (z*(R x u w)))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3982 x z u w y)) (e3992 x z u w (T y (z*(R x u w))))))
theorem e3994 [Identities X] (x y z u w : X) : (K x (T y (s z (R x u w)))) = (K x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e17 z (R x u w)))) (e3993 x y (s z (R x u w)) u w)))
theorem e3995 [Identities X] (x y z u w : X) : (K x (T y (b (R x z u) w))) = (K x (T y w)) :=
  (Eq.trans (Eq.symm (e3979 x y w z u)) (e3994 x y w z u))
theorem e3996 [Identities X] (x y z u w : X) : (K x (T y ((R x z u)*w))) = (K x (T y w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e9 (R x z u) w))) (e3995 x y z u ((R x z u)*w))))
theorem e3997 [Identities X] (x y z u w : X) : (K x (T y ((R x z u)*w))) = ((K x y)*(K x (K y w))) :=
  (Eq.symm (Eq.trans (e3968 x y w) (Eq.symm (e3996 x y z u w))))
theorem e3998 [Identities X] (x y z u w : X) : (K x (K y ((R x z u)*w))) = (K x (K y w)) :=
  (e3969 x y ((R x z u)*w) (K x (K y w)) (e3997 x y z u w))
theorem e3999 [Identities X] (x y z u : X) : (K x (K y ((x*z)*u))) = (K x (K y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e72 x z u))) (e3998 x y z u (z*u)))
theorem e4000 [Identities X] (x y z : X) : ((K x (K y z))*(K z y)) = (T (K z y) x) :=
  (Eq.symm (Eq.trans (e2563 (K z y) x) (congrArg (fun j : X => (j*(K z y))) (e2541 z y x))))
theorem e4001 [Identities X] (x y z : X) : ((K x (K y z))*(K z y)) = (K z (T y x)) :=
  (Eq.trans (e4000 x y z) (Eq.symm (e2558 z y x)))
theorem e4002 [Identities X] (x y z : X) : ((K x (K y z))*(K y x)) = (K y (T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y x))) (Eq.symm (e2590 x y z)))) (e4001 z x y))
theorem e4003 [Identities X] (x y z u : X) : ((K x (K y (z*u)))*(K y x)) = (K y (T x ((x*z)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y x))) (e3999 x y z u))) (e4002 x y ((x*z)*u)))
theorem e4004 [Identities X] (x y z u : X) : (K x (T y ((y*z)*u))) = (K x (T y (z*u))) :=
  (Eq.trans (Eq.symm (e4003 y x z u)) (e4002 y x (z*u)))
theorem e4005 [Identities X] (x y z u : X) : (K x (T y ((b y z)*u))) = (K x (T y (z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (j*u)))) (e3 y z))) (e4004 x y (b y z) u)))
theorem e4006 [Identities X] (x y z : X) : (K (b x y) (T x (y*z))) = (K (b x y) (T x z)) :=
  (Eq.trans (Eq.symm (e4005 (b x y) x y z)) (e3370 (b x y) x z))
theorem e4007 [Identities X] (x y z u : X) : (K x (T (T y z) u)) = (T (K x (T y u)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e63 y u z))) (e2558 x (T y u) z))
theorem e4008 [Identities X] (x y z u : X) : (L (T (K x (T y (z*u))) u) u z) = (s (z*((K x y)*u)) (z*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u z)) (e4007 x y u (z*u)))) (e3960 x y u z))
theorem e4009 [Identities X] (x y z : X) : (L (T (K (b x y) (T x z)) z) z y) = (s (y*((K (b x y) x)*z)) (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (T j z) z y)) (e4006 x y z))) (e4008 (b x y) x y z))
theorem e4010 [Identities X] (x y z : X) : (s (x*((K (b y x) y)*z)) (x*z)) = (L (K (b y x) y) z x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z x)) (e2594 (b y x) y z))) (e4009 y x z)))
theorem e4011 [Identities X] (x y z : X) : ((L (K (b x y) x) z y)*(y*z)) = (y*((K (b x y) x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (e4010 y x z))) (e17 (y*((K (b x y) x)*z)) (y*z)))
theorem e4012 [Identities X] (x y z : X) : ((L (K x y) z (y*x))*((y*x)*z)) = ((y*x)*((K (b y (y*x)) y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (K j y) z (y*x))*((y*x)*z))) (e9 y x))) (e4011 y (y*x) z))
theorem e4013 [Identities X] (x y z : X) : ((L (K x y) z (y*x))*((y*x)*z)) = ((y*x)*((K x y)*z)) :=
  (Eq.trans (e4012 x y z) (congrArg (fun j : X => ((y*x)*((K j y)*z))) (e9 y x)))
theorem e4014 [Identities X] (x y z : X) : (s ((x*y)*((K y x)*z)) ((x*y)*z)) = (L (K y x) z (x*y)) :=
  (e19 (L (K y x) z (x*y)) ((x*y)*z) ((x*y)*((K y x)*z)) (e4013 y x z))
theorem e4015 [Identities X] (x y z : X) : (K x (s ((y*x)*z) ((y*x)*(b y z)))) = (L (K x y) z (y*x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3967 x (y*x) z y))) (e4014 y x z))
theorem e4016 [Identities X] (x y z u w : X) : (K (T x y) (b (z*(K u x)) w)) = (K (T x y) (b z w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x y) (b (z*j) w))) (e3587 y u x))) (e2813 (T x y) z (s (y*u) y) w))
theorem e4017 [Identities X] (x y z : X) : (T x (y*(K z x))) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e2474 y z x))) (e2651 x (y*(K z x)) z)))
theorem e4018 [Identities X] (x y z : X) : (K (T x y) (b y z)) = (K x (s z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x y) j)) (e43 z y))) (e2600 x y (s z y)))
theorem e4019 [Identities X] (x y z u : X) : (K (T x y) (b (y*(K z x)) u)) = (K x (s u (y*(K z x)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b (y*(K z x)) u))) (e4017 x y z))) (e4018 x (y*(K z x)) u))
theorem e4020 [Identities X] (x y z u : X) : (K (T x y) (b y z)) = (K x (s z (y*(K u x)))) :=
  (Eq.trans (Eq.symm (e4016 x y y u z)) (e4019 x y u z))
theorem e4021 [Identities X] (x y z u : X) : (K x (s y (z*(K u x)))) = (K x (s y z)) :=
  (Eq.trans (Eq.symm (e4020 x z y u)) (e4018 x z y))
theorem e4022 [Identities X] (x y z : X) : (K x (s y (z*x))) = (K x (s y (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e6 x z))) (e4021 x y (x*z) z))
theorem e4023 [Identities X] (x y z : X) : (T (x*(s (s y z) x)) z) = (x*(s (b z y) x)) :=
  (Eq.trans (e2136 x (s y z) z) (congrArg (fun j : X => (x*(s j x))) (e43 y z)))
theorem e4024 [Identities X] (x y z : X) : ((x*(s (s y z) x))*z) = (z*(x*(s (b z y) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*j)) (e4023 x y z))) (e23 z (x*(s (s y z) x)))))
theorem e4025 [Identities X] (x y z u : X) : ((x*(b y z))*(u*(s (b (x*(b y z)) z) u))) = (((u*(s (s y x) u))*x)*(b y z)) :=
  (Eq.trans (Eq.symm (e4024 u z (x*(b y z)))) (e1641 u z x y))
theorem e4026 [Identities X] (x y z u : X) : ((x*(b y z))*(u*(s (b (x*(b y z)) z) u))) = ((x*(u*(s (b x y) u)))*(b y z)) :=
  (Eq.trans (e4025 x y z u) (congrArg (fun j : X => (j*(b y z))) (e4024 u y x)))
theorem e4027 [Identities X] (x y z u : X) : ((x*(y*(s (b x (s z u)) y)))*(b (s z u) z)) = ((x*u)*(y*(s (b (x*(b (s z u) z)) z) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(y*(s (b (x*(b (s z u) z)) z) y)))) (e97 z u))) (e4026 x (s z u) z y)))
theorem e4028 [Identities X] (x y z u : X) : ((x*(y*(s (b x (s z u)) y)))*(b (s z u) z)) = ((x*u)*(y*(s (b (x*u) z) y))) :=
  (Eq.trans (e4027 x y z u) (congrArg (fun j : X => ((x*u)*(y*(s (b (x*j) z) y)))) (e97 z u)))
theorem e4029 [Identities X] (x y z u : X) : ((x*(y*(s (b x (s z u)) y)))*u) = ((x*u)*(y*(s (b (x*u) z) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(y*(s (b x (s z u)) y)))*j)) (e97 z u))) (e4028 x y z u))
theorem e4030 [Identities X] (x y z u : X) : (((s x y)*(s (z*(b (s x y) u)) z))*y) = (x*(s (z*(b ((s x y)*y) (u*y))) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (z*(b ((s x y)*y) (u*y))) z))) (e17 x y))) (e75 (s x y) y z u)))
theorem e4031 [Identities X] (x y z u : X) : (((s x y)*(s (z*(b (s x y) u)) z))*y) = (x*(s (z*(b x (u*y))) z)) :=
  (Eq.trans (e4030 x y z u) (congrArg (fun j : X => (x*(s (z*(b j (u*y))) z))) (e17 x y)))
theorem e4032 [Identities X] (x y z u : X) : (s (x*(s (y*(b x (z*u))) y)) u) = ((s x u)*(s (y*(b (s x u) z)) y)) :=
  (e19 ((s x u)*(s (y*(b (s x u) z)) y)) u (x*(s (y*(b x (z*u))) y)) (e4031 x u y z))
theorem e4033 [Identities X] (x y z : X) : ((s x y)*(s (z*(b (s x y) (1:X))) z)) = (s (x*(s (z*(b x y)) z)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(s (z*(b x j)) z)) y)) (e8 y))) (e4032 x z (1:X) y)))
theorem e4034 [Identities X] (x y z : X) : (s (x*(s (y*(b x z)) y)) z) = (K y (b (s x z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2609 (s x z) y)) (e4033 x z y)))
theorem e4035 [Identities X] (x y z u : X) : (s (x*(y*(s (z*(b y (b x u))) z))) u) = (K z (b (s (x*y) u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j u)) (e1636 x y z u))) (e4034 (x*y) z u))
theorem e4036 [Identities X] (x y z : X) : (s (x*(y*(s (b x z) y))) z) = (K y (b (s (x*y) z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(y*(s j y))) z)) (e3 y (b x z)))) (e4035 x y y z))
theorem e4037 [Identities X] (x y z : X) : (s (x*(y*(s (b x z) y))) z) = (K y (s z (x*y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4036 x y z))) (e2834 y (x*y) z))
theorem e4038 [Identities X] (x y z u : X) : (R (K x (s (s y z) (u*x))) (s y z) z) = (s ((u*(x*(s (b u (s y z)) x)))*z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (s y z) z)) (e4037 u x (s y z)))) (e179 (u*(x*(s (b u (s y z)) x))) y z))
theorem e4039 [Identities X] (x y z u : X) : (R (K x (s (s y z) u)) (s y z) z) = (K x (s y (u*z))) :=
  (Eq.trans (e3157 x (s y z) u z) (congrArg (fun j : X => (K x (s j (u*z)))) (e17 y z)))
theorem e4040 [Identities X] (x y z u : X) : (s ((x*(y*(s (b x (s z u)) y)))*u) z) = (K y (s z ((x*y)*u))) :=
  (Eq.trans (Eq.symm (e4038 y z u x)) (e4039 y z u (x*y)))
theorem e4041 [Identities X] (x y z u : X) : (s ((x*y)*(z*(s (b (x*y) u) z))) u) = (K z (s u ((x*z)*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j u)) (e4029 x z u y))) (e4040 x z u y))
theorem e4042 [Identities X] (x y z u : X) : (K x (s y ((z*u)*x))) = (K x (s y ((z*x)*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4041 z u x y)) (e4037 (z*u) x y)))
theorem e4043 [Identities X] (x y z u : X) : (K x (s y ((z*x)*u))) = (K x (s y (x*(z*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4022 x y (z*u))) (e4042 x y z u)))
theorem e4044 [Identities X] (x y z : X) : (K x (s ((y*x)*z) (x*(y*(b y z))))) = (L (K x y) z (y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4015 x y z)) (e4043 x ((y*x)*z) y (b y z))))
theorem e4045 [Identities X] (x y z : X) : (L (K x y) z (y*x)) = (K x (s ((y*x)*z) (x*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s ((y*x)*z) (x*j)))) (e3 y z))) (e4044 x y z)))
theorem e4046 [Identities X] (x y z : X) : (L (K x y) z (y*x)) = (K x (R y x z)) :=
  (Eq.trans (e4045 x y z) (congrArg (fun j : X => (K x j)) (Eq.symm (e48 y x z))))
theorem e4047 [Identities X] (x y z : X) : (K (x*y) ((K y x)*z)) = (K (x*y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*y) ((K j x)*z))) (e9 x y))) (e3925 (x*y) x z))
theorem e4048 [Identities X] (x y z : X) : (T (((K x y)*z)*(K (y*x) z)) (y*x)) = ((K x y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (((K x y)*z)*j) (y*x))) (e4047 y x z))) (e2592 ((K x y)*z) (y*x)))
theorem e4049 [Identities X] (x y z : X) : (x*(T (y*(K x z)) x)) = (y*(T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T j x))) (e2645 y x z))) (e2313 x (y*(T x z))))
theorem e4050 [Identities X] (x y z : X) : (((K x y)*z)*(T (y*x) z)) = ((y*x)*((K x y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((y*x)*j)) (e4048 x y z))) (e4049 (y*x) ((K x y)*z) z)))
theorem e4051 [Identities X] (x y z : X) : (s ((x*y)*((K y x)*z)) (z*(T (x*y) z))) = (L (K y x) z (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*y)*((K y x)*z)) j)) (Eq.symm (e23 z (x*y))))) (e4014 x y z))
theorem e4052 [Identities X] (x y z : X) : (s (((K x y)*z)*(T (y*x) z)) (z*(T (y*x) z))) = (L (K x y) z (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (z*(T (y*x) z)))) (Eq.symm (e4050 x y z)))) (e4051 y x z))
theorem e4053 [Identities X] (x y z : X) : (R (K x y) z (T (y*x) z)) = (L (K x y) z (y*x)) :=
  (Eq.trans (e48 (K x y) z (T (y*x) z)) (e4052 x y z))
theorem e4054 [Identities X] (x y z : X) : (R (K x y) z (T (y*x) z)) = (K x (R y x z)) :=
  (Eq.trans (e4053 x y z) (e4046 x y z))
theorem e4055 [Identities X] (x y z : X) : ((K x (R y x z))*((y*x)*z)) = (((K x y)*z)*(T (y*x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((y*x)*z))) (e4054 x y z))) (e2259 (K x y) z (y*x)))
theorem e4056 [Identities X] (x y z : X) : (((K x y)*z)*(T (y*x) z)) = ((y*((K x y)*x))*z) :=
  (Eq.trans (Eq.symm (e4055 x y z)) (e3476 x y x z))
theorem e4057 [Identities X] (x y z : X) : (((K x y)*z)*(T (y*x) z)) = ((x*y)*z) :=
  (Eq.trans (e4056 x y z) (congrArg (fun j : X => (j*z)) (e3935 y x)))
theorem e4058 [Identities X] (x y z : X) : ((x*y)*((K y x)*z)) = ((y*x)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (e4057 y x z)) (e4050 y x z)))
theorem e4059 [Identities X] (x y z : X) : (x*((K (b y x) y)*z)) = (((b y x)*y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K (b y x) y)*z))) (e3 y x))) (e4058 y (b y x) z))
theorem e4060 [Identities X] (x y z : X) : ((L (K (b x y) x) z y)*(y*z)) = (((b x y)*x)*z) :=
  (Eq.trans (e4011 x y z) (e4059 y x z))
theorem e4061 [Identities X] (x y z u : X) : (T ((b x y)*x) (z*(K u y))) = ((b x (T y z))*x) :=
  (Eq.trans (e2044 x y (z*(K u y))) (congrArg (fun j : X => ((b x j)*x)) (e4017 y z u)))
theorem e4062 [Identities X] (x y z u : X) : (T ((b x y)*x) (z*(K u y))) = (T ((b x y)*x) z) :=
  (Eq.symm (Eq.trans (e2044 x y z) (Eq.symm (e4061 x y z u))))
theorem e4063 [Identities X] (x y z u : X) : (T ((b x y)*x) (b z (T u y))) = (T ((b x y)*x) (b z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((b x y)*x) j)) (e2925 z u y))) (e4062 x y (b z u) (b y (s y (b (b z u) (b z (1:X)))))))
theorem e4064 [Identities X] (x y z u : X) : (b (L (s x (s x y)) z u) (L y z u)) = (K (L y z u) (b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j z u) (L y z u))) (Eq.symm (e2236 x y)))) (e3529 y (b y x) z u))
theorem e4065 [Identities X] (x y z u : X) : (s ((s x y)*(L y z u)) (s x y)) = (L (s x (s x y)) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((s x y)*(L j z u)) (s x y))) (e97 x y))) (e332 (s x y) x z u))
theorem e4066 [Identities X] (x y z u : X) : (b (L (s x (s x y)) z u) (L y z u)) = (K (L y z u) (s x y)) :=
  (Eq.symm (Eq.trans (e2385 (L y z u) (s x y)) (congrArg (fun j : X => (b j (L y z u))) (e4065 x y z u))))
theorem e4067 [Identities X] (x y z u : X) : (K (L x y z) (s u x)) = (K (L x y z) (b x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4064 u x y z)) (e4066 u x y z)))
theorem e4068 [Identities X] (x y : X) : (b (s x y) (T x (b (s x y) (1:X)))) = (x*(s y x)) :=
  (Eq.trans (e2158 (s x y) x) (congrArg (fun j : X => (x*(s j x))) (e97 x y)))
theorem e4069 [Identities X] (x y : X) : (b x (T (x*y) (b x (1:X)))) = ((b (b x (1:X)) y)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (e248 x y (b x (1:X)))) (e23 (b x (1:X)) (b (b x (1:X)) y)))
theorem e4070 [Identities X] (x y : X) : (b (s x y) (T x (b (s x y) (1:X)))) = ((b (b (s x y) (1:X)) y)*(b (s x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) (T j (b (s x y) (1:X))))) (e17 x y))) (e4069 (s x y) y))
theorem e4071 [Identities X] (x y : X) : ((b (b (s x y) (1:X)) y)*(b (s x y) (1:X))) = (x*(s y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4068 x y)) (e4070 x y)))
theorem e4072 [Identities X] (x y z : X) : (b (s x y) (T (x*(K y z)) (b (s x y) (1:X)))) = ((b (b (s x y) (1:X)) (T y z))*(b (s x y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) (T j (b (s x y) (1:X))))) (e2443 x y z))) (e4069 (s x y) (T y z)))
theorem e4073 [Identities X] (x y z : X) : (T ((b (b (s x y) (1:X)) y)*(b (s x y) (1:X))) z) = (b (s x y) (T (x*(K y z)) (b (s x y) (1:X)))) :=
  (Eq.trans (e2044 (b (s x y) (1:X)) y z) (Eq.symm (e4072 x y z)))
theorem e4074 [Identities X] (x y z : X) : (b (s x y) (T (x*(K y z)) (b (s x y) (1:X)))) = (T (x*(s y x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e4071 x y))) (e4073 x y z)))
theorem e4075 [Identities X] (x y z : X) : (b (s x y) (x*(K y z))) = (T y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(K y z)))) (e3055 x y z))) (e97 (x*(K y z)) (T y z)))
theorem e4076 [Identities X] (x y : X) : ((K x (b y (1:X)))*(b y x)) = (x*(s (b y x) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y x))) (e3233 x y))) (e3926 x (b y x)))
theorem e4077 [Identities X] (x y : X) : ((K x (b y (1:X)))*(b y x)) = (b y (T x (b y (1:X)))) :=
  (Eq.symm (Eq.trans (e2158 y x) (Eq.symm (e4076 x y))))
theorem e4078 [Identities X] (x y : X) : (s (b x y) (b x (T y (b x (1:X))))) = (K (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b x y) j)) (e4077 y x))) (e2831 (b x y) y (b x (1:X))))
theorem e4079 [Identities X] (x y z : X) : (s (T x y) (b (s z x) (T (z*(K x y)) (b (s z x) (1:X))))) = (K (b (s z x) (1:X)) (z*(K x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (s z x) (T (z*(K x y)) (b (s z x) (1:X)))))) (e4075 z x y))) (e4078 (s z x) (z*(K x y))))
theorem e4080 [Identities X] (x y z : X) : (K (b (s x y) (1:X)) (x*(K y z))) = (s (T y z) (T (x*(s y x)) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T y z) j)) (e4074 x y z))) (e4079 y z x)))
theorem e4081 [Identities X] (x y : X) : (K (s x y) y) = (K (b y x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e43 x y))) (e3901 (s x y) y)))
theorem e4082 [Identities X] (x y : X) : (b (x*(s y x)) y) = (K (b x y) x) :=
  (Eq.trans (e1085 x y) (e4081 y x))
theorem e4083 [Identities X] (x y : X) : ((x*(s y x))*(K (b x y) x)) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(s y x))*j)) (e4082 x y))) (e3 (x*(s y x)) y))
theorem e4084 [Identities X] (x y : X) : (s x (y*(s x y))) = (K (b y x) y) :=
  (Eq.trans (e2151 x y) (e2235 y x))
theorem e4085 [Identities X] (x y z : X) : ((b x (T (x*(s y x)) z))*x) = (T y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (Eq.symm (e2041 x y z)))) (e17 (T y z) x))
theorem e4086 [Identities X] (x y z : X) : ((b (x*(s y x)) (T ((x*(s y x))*(K (b x y) x)) z))*(x*(s y x))) = (T y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (x*(s y x)) (T ((x*(s y x))*j) z))*(x*(s y x)))) (e4084 y x))) (e4085 (x*(s y x)) y z))
theorem e4087 [Identities X] (x y z : X) : ((b (x*(s y x)) (T y z))*(x*(s y x))) = (T y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (x*(s y x)) (T j z))*(x*(s y x)))) (e4083 x y))) (e4086 x y z))
theorem e4088 [Identities X] (x y z : X) : (s (T x y) (z*(s x z))) = (b (z*(s x z)) (T x y)) :=
  (e19 (b (z*(s x z)) (T x y)) (z*(s x z)) (T x y) (e4087 z x y))
theorem e4089 [Identities X] (x y z : X) : (s (T x y) (s (T x y) (z*(s x z)))) = (z*(s x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) j)) (Eq.symm (e4088 x y z)))) (e165 (T x y) (z*(s x z))))
theorem e4090 [Identities X] (x y z u : X) : (s (T x y) (T (z*(s x z)) u)) = (b (T (z*(s x z)) u) (T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j u) (T x y))) (e4089 x y z))) (e3847 (T x y) (z*(s x z)) u)))
theorem e4091 [Identities X] (x y z : X) : (K (b (s x y) (1:X)) (x*(K y z))) = (b (T (x*(s y x)) z) (T y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4080 x y z))) (e4090 y z x z))
theorem e4092 [Identities X] (x y z : X) : (b (T (x*(s y x)) z) (T y z)) = (K (b x (T y z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T y z))) (Eq.symm (e2136 x y z)))) (e4082 x (T y z)))
theorem e4093 [Identities X] (x y z : X) : (K (b (s x y) (1:X)) (x*(K y z))) = (K (b x (T y z)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e4091 x y z))) (e4092 x y z))
theorem e4094 [Identities X] (x y z : X) : (K (b x y) (T z x)) = (K (s y x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T z x))) (e43 y x))) (e2600 (s y x) x z))
theorem e4095 [Identities X] (x y z u : X) : (b (b (x*(K y z)) x) u) = ((K y z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (Eq.symm (e2475 x y z)))) (e2524 z y u))
theorem e4096 [Identities X] (x y z u : X) : (K x (T (y*(K z u)) y)) = (K x ((K z u)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4095 y z u y))) (e2839 x (y*(K z u)) y)))
theorem e4097 [Identities X] (x y z u : X) : (K (s x y) (y*(K z u))) = (K (b y x) ((K z u)*y)) :=
  (Eq.trans (Eq.symm (e4094 y x (y*(K z u)))) (e4096 (b y x) y z u))
theorem e4098 [Identities X] (x y z u : X) : (K (b (s x y) (1:X)) (x*(K z u))) = (K (b x y) ((K z u)*x)) :=
  (Eq.trans (e2940 x y (x*(K z u))) (e4097 y x z u))
theorem e4099 [Identities X] (x y z : X) : (K (b x y) ((K y z)*x)) = (K (b x (T y z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e4093 x y z)) (e4098 x y y z)))
theorem e4100 [Identities X] (x y z : X) : (((K x y)*x)*z) = ((K x y)*(x*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*z))) (e3170 x y z))) (e72 (K x y) x z)))
theorem e4101 [Identities X] (x y z : X) : (L x y (K y z)) = x :=
  (e230 (K y z) y x x (e4100 y z x))
theorem e4102 [Identities X] (x y z u : X) : (K (L (b x y) x (K y z)) u) = (K (b x y) u) :=
  (Eq.trans (Eq.symm (e3699 x y u (K y z))) (e4101 (K (b x y) u) y z))
theorem e4103 [Identities X] (x y z : X) : ((K (b x y) ((K y z)*x))*((K y z)*(x*(b x y)))) = ((L (b x y) x (K y z))*((K y z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K y z)*(x*(b x y))))) (e4102 x y z ((K y z)*x)))) (e2963 (b x y) x (K y z)))
theorem e4104 [Identities X] (x y z : X) : ((K (b x (T y z)) x)*((K y z)*(x*(b x y)))) = ((L (b x y) x (K y z))*((K y z)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((K y z)*(x*(b x y))))) (e4099 x y z))) (e4103 x y z))
theorem e4105 [Identities X] (x y z : X) : ((L (b x y) x (K y z))*((K y z)*x)) = ((K (b x (T y z)) x)*((K y z)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (T y z)) x)*((K y z)*j))) (e3 x y))) (e4104 x y z)))
theorem e4106 [Identities X] (x y z : X) : ((L (b x y) x (K y z))*((K y z)*x)) = ((K (b x (T y z)) x)*(T y z)) :=
  (Eq.trans (e4105 x y z) (congrArg (fun j : X => ((K (b x (T y z)) x)*j)) (Eq.symm (e2563 y z))))
theorem e4107 [Identities X] (x y z : X) : ((L (b x y) x (K y z))*((K y z)*x)) = ((b x (T y z))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e4106 x y z))) (e3452 x (T y z)))
theorem e4108 [Identities X] (x y z : X) : ((L (b x y) x (K y z))*((K y z)*x)) = (T ((b x y)*x) z) :=
  (Eq.symm (Eq.trans (e2044 x y z) (Eq.symm (e4107 x y z))))
theorem e4109 [Identities X] (x y z u w : X) : ((L (b x (L y z u)) x (K (L y z u) (b y w)))*((K (L y z u) (s w y))*x)) = (T ((b x (L y z u))*x) (s w y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (b x (L y z u)) x j)*((K (L y z u) (s w y))*x))) (e4067 y z u w))) (e4108 x (L y z u) (s w y)))
theorem e4110 [Identities X] (x y z u w : X) : ((L (b x (L y z u)) x (K (L y z u) (b y w)))*((K (L y z u) (b y w))*x)) = (T ((b x (L y z u))*x) (s w y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L (b x (L y z u)) x (K (L y z u) (b y w)))*(j*x))) (e4067 y z u w))) (e4109 x y z u w))
theorem e4111 [Identities X] (x y z u w : X) : (T ((b x (L y z u))*x) (s w y)) = (T ((b x (L y z u))*x) (b y w)) :=
  (Eq.trans (Eq.symm (e4110 x y z u w)) (e4108 x (L y z u) (b y w)))
theorem e4112 [Identities X] (x y : X) : (K (b (T x y) y) x) = (K (b x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (Eq.symm (e3836 x y)))) (e3835 x y))
theorem e4113 [Identities X] (x y : X) : (T (x*(K (b (T x y) y) x)) y) = (s y (s (T y x) x)) :=
  (Eq.trans (e3844 x y y) (congrArg (fun j : X => (s y j)) (Eq.symm (e2551 y x))))
theorem e4114 [Identities X] (x y : X) : (T (x*(K (b x y) x)) y) = (s y (s (T y x) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) y)) (e4112 x y))) (e4113 x y))
theorem e4115 [Identities X] (x y : X) : (T (x*(K (b x y) x)) y) = (L x (b x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e2236 y x))) (e2256 y x))
theorem e4116 [Identities X] (x y : X) : (L x (b x y) x) = (s y (s (T y x) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4114 x y)) (e4115 x y)))
theorem e4117 [Identities X] (x y z : X) : (T ((b x (s y z))*x) z) = ((b x (b z y))*x) :=
  (Eq.trans (e2044 x (s y z) z) (congrArg (fun j : X => ((b x j)*x)) (e43 y z)))
theorem e4118 [Identities X] (x y z : X) : (T ((b x (L y (b y z) y))*x) (s (T z y) y)) = ((b x (b (s (T z y) y) z))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((b x j)*x) (s (T z y) y))) (Eq.symm (e4116 y z)))) (e4117 x z (s (T z y) y)))
theorem e4119 [Identities X] (x y z : X) : (T ((b x (L y (b y z) y))*x) (s (T z y) y)) = ((b x (T y z))*x) :=
  (Eq.trans (e4118 x y z) (congrArg (fun j : X => ((b x j)*x)) (e2552 z y)))
theorem e4120 [Identities X] (x y z : X) : (T ((b x (L y (b y z) y))*x) (s (T z y) y)) = (T ((b x y)*x) z) :=
  (Eq.symm (Eq.trans (e2044 x y z) (Eq.symm (e4119 x y z))))
theorem e4121 [Identities X] (x y z : X) : (T ((b x (L y (b y z) y))*x) (b y (T z y))) = (T ((b x y)*x) z) :=
  (Eq.trans (Eq.symm (e4111 x y (b y z) y (T z y))) (e4120 x y z))
theorem e4122 [Identities X] (x y z u w : X) : (L (T ((b x y)*x) z) u w) = (T ((b x (L y u w))*x) z) :=
  (Eq.trans (e41 ((b x y)*x) z u w) (congrArg (fun j : X => (T j z)) (e2230 x y u w)))
theorem e4123 [Identities X] (x y z : X) : (L (T ((b x y)*x) (b y (T z y))) (b y z) y) = (T ((b x y)*x) z) :=
  (Eq.trans (e4122 x y (b y (T z y)) (b y z) y) (e4121 x y z))
theorem e4124 [Identities X] (x y z : X) : (L (T ((b x y)*x) (b y z)) (b y z) y) = (T ((b x y)*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b y z) y)) (e4063 x y y z))) (e4123 x y z))
theorem e4125 (x y z : X) : (L (T x (b y z)) (b y z) y) = (b z (y*(x*(b y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b z (y*j))) (e23 (b y z) x))) (e1253 z y (T x (b y z)))))
theorem e4126 [Identities X] (x y z : X) : (b x (y*(((b z y)*z)*(b y x)))) = (T ((b z y)*z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e4124 z y x)) (e4125 ((b z y)*z) y x)))
theorem e4127 [Identities X] (x y z : X) : (x*(T ((b y z)*y) x)) = (z*(((b y z)*y)*(b z x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e4126 x z y))) (e3 x (z*(((b y z)*y)*(b z x)))))
theorem e4128 [Identities X] (x y z : X) : (x*(((b y x)*y)*(b x z))) = (((b y x)*y)*z) :=
  (Eq.trans (Eq.symm (e4127 z y x)) (e23 z ((b y x)*y)))
theorem e4129 [Identities X] (x y z : X) : (((b x y)*x)*(b y z)) = ((K (b x y) x)*z) :=
  (e2 y ((K (b x y) x)*z) (((b x y)*x)*z) (((b x y)*x)*(b y z)) (e4059 y x z) (e4128 y x z))
theorem e4130 [Identities X] (x y z : X) : ((K (b x y) x)*(y*z)) = (((b x y)*x)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((b x y)*x)*j)) (e9 y z))) (e4129 x y (y*z))))
theorem e4131 [Identities X] (x y z : X) : (L (K (b x y) x) z y) = (K (b x y) x) :=
  (Eq.symm (e16 (L (K (b x y) x) z y) (y*z) (((b x y)*x)*z) (K (b x y) x) (e4060 x y z) (e4130 x y z)))
theorem e4132 [Identities X] (x y z : X) : ((x*y)*(K (b z x) z)) = (x*(y*(K (b z x) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e4131 z x y))) (e37 x y (K (b z x) z)))
theorem e4133 [Identities X] (x y z u : X) : ((x*y)*(L (K (b z x) z) x u)) = (x*(y*(K (b z x) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e3010 z x u)))) (e4132 x y z))
theorem e4134 [Identities X] (x y z : X) : ((K x y)*((b z x)*z)) = ((T x y)*(K (b z x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e725 x z))) (e2768 x y ((b z x)*z))))
theorem e4135 [Identities X] (x y z : X) : (b ((K x y)*(z*x)) ((K x y)*z)) = (L (b x (1:X)) x ((K x y)*z)) :=
  (Eq.symm (Eq.trans (e38 x ((K x y)*z)) (congrArg (fun j : X => (b j ((K x y)*z))) (e2890 x y z))))
theorem e4136 [Identities X] (x y z : X) : (K (b (L x y x) (1:X)) z) = (K (b x (1:X)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e2859 x z y)) (e2383 x z y x)))
theorem e4137 [Identities X] (x y z : X) : (K (b (R x y x) (1:X)) z) = (K (b x (1:X)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) z)) (e2340 x y))) (e4136 (R x y x) y z)))
theorem e4138 [Identities X] (x y z u : X) : ((K (b (R x y z) (1:X)) u)*(y*z)) = (((K (b x (1:X)) u)*y)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*z))) (e3973 x u y z))) (e72 (K (b x (1:X)) u) y z))
theorem e4139 [Identities X] (x y z : X) : (((K (b x (1:X)) y)*z)*x) = ((K (b x (1:X)) y)*(z*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*x))) (e4137 x z y))) (e4138 x z x y)))
theorem e4140 [Identities X] (x y z : X) : (L x y (K (b x (1:X)) z)) = x :=
  (e230 (K (b x (1:X)) z) y x x (e4139 x z y))
theorem e4141 [Identities X] (x y z : X) : (L (b x (1:X)) y (K x z)) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (1:X)) y j)) (e1141 x z))) (e4140 (b x (1:X)) y z))
theorem e4142 [Identities X] (x y z : X) : (L (L (b x (1:X)) (y*x) z) x y) = (b (z*(y*x)) (z*y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e191 x (y*x) z y))) (e209 (y*x) y z))
theorem e4143 [Identities X] (x y z : X) : (b ((K x y)*(z*x)) ((K x y)*z)) = (L (b x (1:X)) x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x z)) (e4141 x (z*x) y))) (e4142 x z (K x y))))
theorem e4144 [Identities X] (x y z : X) : (L (b x (1:X)) x ((K x y)*z)) = (L (b x (1:X)) x z) :=
  (Eq.trans (Eq.symm (e4135 x y z)) (e4143 x y z))
theorem e4145 [Identities X] (x y z : X) : (L (b x (1:X)) x (y*(K x z))) = (L (b x (1:X)) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (1:X)) x j)) (e2595 x z y))) (e4144 x (T z y) y))
theorem e4146 [Identities X] (x y z : X) : (L (b x (1:X)) x (y*(K x z))) = (b (y*(T x z)) (y*(K x z))) :=
  (Eq.trans (e38 x (y*(K x z))) (congrArg (fun j : X => (b j (y*(K x z)))) (e2445 y x z)))
theorem e4147 [Identities X] (x y z : X) : (b (x*(T y z)) (x*(K y z))) = (L (b y (1:X)) (T y z) x) :=
  (Eq.symm (Eq.trans (e30 (b y (1:X)) (T y z) x) (congrArg (fun j : X => (b (x*(T y z)) (x*j))) (Eq.symm (e2539 y z)))))
theorem e4148 [Identities X] (x y z : X) : (L (b x (1:X)) x (y*(K x z))) = (L (b x (1:X)) (T x z) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e4146 x y z))) (e4147 y x z))
theorem e4149 [Identities X] (x y z : X) : (L (b x (1:X)) (T x y) z) = (L (b x (1:X)) x z) :=
  (Eq.symm (Eq.trans (Eq.symm (e4145 x z y)) (e4148 x z y)))
theorem e4150 [Identities X] (x y z : X) : (x*(y*(s (z*(b y (b x (1:X)))) z))) = (K z (b (x*y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e2609 (x*y) z)) (e1636 x y z (1:X))))
theorem e4151 [Identities X] (x y : X) : (x*(y*(s (b x (1:X)) y))) = (K y (b (x*y) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(y*(s j y)))) (e3 y (b x (1:X))))) (e4150 x y y))
theorem e4152 [Identities X] (x y : X) : (x*(y*(s (b x (1:X)) y))) = (K y (b x (b y (1:X)))) :=
  (Eq.trans (e4151 x y) (e3002 y x (1:X)))
theorem e4153 [Identities X] (x y z u : X) : (b x (L (x*(s y x)) z u)) = (s (L y z u) x) :=
  (Eq.symm (e19 (b x (L (x*(s y x)) z u)) x (L y z u) (e2228 x y z u)))
theorem e4154 [Identities X] (x y z u : X) : (L (x*(s y x)) z u) = (x*(s (L y z u) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e4153 x y z u))) (e3 x (L (x*(s y x)) z u))))
theorem e4155 (x y z : X) : (L (L (b x (1:X)) x y) (y*x) z) = (b (z*(y*x)) (z*y)) :=
  (Eq.trans (e30 (L (b x (1:X)) x y) (y*x) z) (congrArg (fun j : X => (b (z*(y*x)) (z*j))) (e113 y x)))
theorem e4156 [Identities X] (x y z : X) : (x*(K y (b (b x z) (1:X)))) = (z*(s (y*(b z x)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2609 (b x z) y))) (e378 x z y))
theorem e4157 [Identities X] (x y z : X) : (x*(K y (b z x))) = (z*(s (y*(b z x)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e2484 y x z))) (e4156 x y z))
theorem e4158 [Identities X] (x y z : X) : ((x*(s (s y z) x))*z) = (y*(K x (b (x*z) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e4157 y x (x*z)))) (e1628 x z y)))
theorem e4159 [Identities X] (x y z : X) : ((x*(s (s y z) x))*z) = (y*(K x (b z (b x y)))) :=
  (Eq.trans (e4158 x y z) (congrArg (fun j : X => (y*j)) (e2878 x z y)))
theorem e4160 [Identities X] (x y z : X) : (x*(K y (b z (b y x)))) = (z*(y*(s (b z x) y))) :=
  (Eq.trans (Eq.symm (e4159 y x z)) (e4024 y x z))
theorem e4161 [Identities X] (x y z : X) : (b (x*(y*(s (b x z) y))) z) = (K (b x (b y z)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e4160 z y x))) (e2475 z y (b x (b y z))))
theorem e4162 [Identities X] (x y z u : X) : (b ((x*(y*z))*(u*(s (L (L (b z (1:X)) z y) (y*z) x) u))) (x*y)) = (K (b (x*(y*z)) (b u (x*y))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*(y*z))*(u*(s j u))) (x*y))) (Eq.symm (e4155 z y x)))) (e4161 (x*(y*z)) u (x*y)))
theorem e4163 [Identities X] (x y z u : X) : (b ((x*(y*z))*(L (u*(s (L (b z (1:X)) z y) u)) (y*z) x)) (x*y)) = (K (b (x*(y*z)) (b u (x*y))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*(y*z))*j) (x*y))) (Eq.symm (e4154 u (L (b z (1:X)) z y) (y*z) x)))) (e4162 x y z u))
theorem e4164 [Identities X] (x y z u : X) : (b ((x*(y*z))*(L (L (u*(s (b z (1:X)) u)) z y) (y*z) x)) (x*y)) = (K (b (x*(y*z)) (b u (x*y))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((x*(y*z))*(L j (y*z) x)) (x*y))) (Eq.symm (e4154 u (b z (1:X)) z y)))) (e4163 x y z u))
theorem e4165 [Identities X] (x y z u : X) : (b (x*((y*z)*(L (u*(s (b z (1:X)) u)) z y))) (x*y)) = (K (b (x*(y*z)) (b u (x*y))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*y))) (e37 x (y*z) (L (u*(s (b z (1:X)) u)) z y)))) (e4164 x y z u))
theorem e4166 [Identities X] (x y z u : X) : (b (x*(y*(z*(u*(s (b z (1:X)) u))))) (x*y)) = (K (b (x*(y*z)) (b u (x*y))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (x*y))) (e37 y z (u*(s (b z (1:X)) u))))) (e4165 x y z u))
theorem e4167 [Identities X] (x y z u : X) : (b (x*(y*(K z (b u (b z (1:X)))))) (x*y)) = (K (b (x*(y*u)) (b z (x*y))) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*j)) (x*y))) (e4152 u z))) (e4166 x y u z))
theorem e4168 [Identities X] (x y z u : X) : (K (b (x*(y*z)) (b u (x*y))) u) = (L (K (b z (b u (1:X))) u) y x) :=
  (Eq.trans (Eq.symm (e4167 x y u z)) (e2479 x y u (b z (b u (1:X)))))
theorem e4169 [Identities X] (x y z u : X) : (L (K (b x (b y (1:X))) y) z u) = (K (b (L (x*y) z u) (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e3011 x y (1:X)))) (e2383 (x*y) y z u))
theorem e4170 [Identities X] (x y z u : X) : (K (b (x*(y*z)) (b u (x*y))) u) = (K (b (L (z*u) y x) (1:X)) u) :=
  (Eq.trans (Eq.symm (Eq.symm (e4168 x y z u))) (e4169 z u y x))
theorem e4171 [Identities X] (x y z : X) : ((x*(s (s y (y*z)) x))*(y*z)) = ((y*z)*(x*(s (L (b z (1:X)) z y) x))) :=
  (Eq.trans (e4024 x y (y*z)) (congrArg (fun j : X => ((y*z)*(x*(s j x)))) (Eq.symm (e38 z y))))
theorem e4172 [Identities X] (x y z : X) : ((x*y)*(z*(s (L (b y (1:X)) y x) z))) = ((x*y)*(z*(s (b (x*y) x) z))) :=
  (Eq.trans (Eq.symm (e4171 z x y)) (e4024 z x (x*y)))
theorem e4173 [Identities X] (x y z : X) : ((x*y)*(L (z*(s (b y (1:X)) z)) y x)) = ((x*y)*(z*(s (b (x*y) x) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e4154 z (b y (1:X)) y x)))) (e4172 x y z))
theorem e4174 [Identities X] (x y z : X) : ((x*y)*(z*(s (b (x*y) x) z))) = (x*(y*(z*(s (b y (1:X)) z)))) :=
  (Eq.trans (Eq.symm (e4173 x y z)) (e37 x y (z*(s (b y (1:X)) z))))
theorem e4175 [Identities X] (x y z : X) : ((x*y)*(z*(s (b (x*y) x) z))) = (x*(K z (b y (b z (1:X))))) :=
  (Eq.trans (e4174 x y z) (congrArg (fun j : X => (x*j)) (e4152 y z)))
theorem e4176 [Identities X] (x y z : X) : (K x (b (y*z) (b x y))) = (K x (b z (b x (1:X)))) :=
  (Eq.symm (e2 y (K x (b (y*z) (b x y))) ((y*z)*(x*(s (b (y*z) y) x))) (K x (b z (b x (1:X)))) (e4160 y x (y*z)) (Eq.symm (e4175 y z x))))
theorem e4177 [Identities X] (x y z u : X) : (K (b (x*y) (b z x)) z) = (b (u*(K z (b y (b z (1:X))))) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (u*j) u)) (e4176 z x y))) (e2475 u z (b (x*y) (b z x)))))
theorem e4178 [Identities X] (x y z : X) : (K (b (x*y) (b z x)) z) = (K (b y (b z (1:X))) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e4177 x y z (b y (b z (1:X)))))) (e2386 (b y (b z (1:X))) z))
theorem e4179 [Identities X] (x y z u : X) : (K (b (x*(y*z)) (b u (x*y))) u) = (K (b (L z y x) (b u (1:X))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (b u (x*y))) u)) (e37 x y z))) (e4178 (x*y) (L z y x) u))
theorem e4180 [Identities X] (x y z u : X) : (K (b (L (x*y) z u) (1:X)) y) = (K (b (L x z u) (b y (1:X))) y) :=
  (Eq.trans (Eq.symm (e4170 u z x y)) (e4179 u z x y))
theorem e4181 [Identities X] (x y z : X) : (K (b (b x y) (b z (1:X))) z) = (K (b y (b z x)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (b z x)) z)) (e3 x y))) (e4178 x (b x y) z)))
theorem e4182 [Identities X] (x y z u w : X) : (K (b (L ((b x y)*z) u w) (1:X)) z) = (L (K (b y (b z x)) z) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (e4181 x y z))) (e4169 (b x y) z u w)))
theorem e4183 [Identities X] (x y z u w : X) : (K (b (L (b x y) z u) (b w (1:X))) w) = (L (K (b y (b w x)) w) z u) :=
  (Eq.trans (Eq.symm (e4180 (b x y) w z u)) (e4182 x y w z u))
theorem e4184 [Identities X] (x y z u : X) : (L (K (b (1:X) (b x y)) x) (T y z) u) = (K (b (L (b y (1:X)) y u) (b x (1:X))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (b x (1:X))) x)) (e4149 y z u))) (e4183 y (1:X) (T y z) u x)))
theorem e4185 [Identities X] (x y z u : X) : (L (K (b (1:X) (b x y)) x) (T y z) u) = (L (K (b (1:X) (b x y)) x) y u) :=
  (Eq.trans (Eq.symm (Eq.symm (e4184 x y z u))) (e4183 y (1:X) y u x))
theorem e4186 [Identities X] (x y z u : X) : (L (K (b (1:X) (b x y)) x) (T y z) u) = (L (K (b x y) x) y u) :=
  (Eq.trans (e4185 x y z u) (congrArg (fun j : X => (L (K j x) y u)) (e10 (b x y))))
theorem e4187 [Identities X] (x y z u : X) : (L (K (b x y) x) (T y z) u) = (L (K (b x y) x) y u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K j x) (T y z) u)) (e10 (b x y)))) (e4186 x y z u))
theorem e4188 [Identities X] (x y z : X) : ((x*y)*(L (K (b z x) z) x y)) = (y*((T x y)*(K (b z x) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e4187 z x y y))) (e494 x y (K (b z x) z)))
theorem e4189 [Identities X] (x y z : X) : ((x*y)*(L (K (b z x) z) x y)) = (y*((K x y)*((b z x)*z))) :=
  (Eq.trans (e4188 x y z) (congrArg (fun j : X => (y*j)) (Eq.symm (e4134 x y z))))
theorem e4190 [Identities X] (x y z : X) : (x*((K y x)*((b z y)*z))) = (y*(x*(K (b z y) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4133 y x z x)) (e4189 y x z)))
theorem e4191 [Identities X] (x y z : X) : ((K x y)*(y*((b z x)*z))) = (x*(y*(K (b z x) z))) :=
  (Eq.trans (e3474 x y ((b z x)*z)) (e4190 y x z))
theorem e4192 [Identities X] (x y z : X) : ((x*(K (b y z) y))*z) = (x*((b y z)*y)) :=
  (e3934 z x (x*((b y z)*y)) y (e4191 z x y))
theorem e4193 [Identities X] (x y z : X) : (R x (K (b y z) y) z) = x :=
  (e3903 x y z x (e4192 x y z))
theorem e4194 [Identities X] (x y z : X) : (R x (K y (b y z)) z) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j z)) (e3902 y z))) (e4193 x (b y z) z))
theorem e4195 [Identities X] (x y : X) : ((K x (b x y))*y) = (x*(s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (Eq.symm (e2348 x (b x y))))) (e2134 x y))
theorem e4196 [Identities X] (x y z : X) : ((R x (K y (b y z)) z)*(y*(s z y))) = ((x*(K y (b y z)))*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x (K y (b y z)) z)*j)) (e4195 y z))) (e72 x (K y (b y z)) z))
theorem e4197 [Identities X] (x y z : X) : ((x*(K y (b y z)))*z) = (x*(y*(s z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(s z y)))) (e4194 x y z))) (e4196 x y z)))
theorem e4198 [Identities X] (x y z : X) : ((x*(s (s (y*z) y) x))*y) = (y*(x*(s z x))) :=
  (Eq.trans (e4024 x (y*z) y) (congrArg (fun j : X => (y*(x*(s j x)))) (e9 y z)))
theorem e4199 [Identities X] (x y z : X) : ((x*y)*(K z (b x (b z (x*y))))) = (x*(z*(s y z))) :=
  (Eq.trans (Eq.symm (e4159 z (x*y) x)) (e4198 z x y))
theorem e4200 [Identities X] (x y z : X) : ((x*y)*(K z (b z y))) = (x*(z*(s y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e3448 z x y))) (e4199 x y z))
theorem e4201 [Identities X] (x y z : X) : ((x*(K y (b y z)))*z) = ((x*z)*(K y (b y z))) :=
  (Eq.symm (Eq.trans (e4200 x z y) (Eq.symm (e4197 x y z))))
theorem e4202 [Identities X] (x y z : X) : (R (K x (b x y)) z y) = (K x (b x y)) :=
  (e3898 z x y (K x (b x y)) (e4201 z x y))
theorem e4203 [Identities X] (x y z : X) : (x*(T y z)) = (z*y) → (T z y) = x :=
  fun h1 => (e18 (T z y) (T y z) x (Eq.trans (e1743 z y) (Eq.symm h1)))
theorem e4204 [Identities X] (x y z : X) : (K x ((K y (b y x))*z)) = (K x z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2615 (b y x) y z))) (e3925 x y ((K y (b y x))*z))))
theorem e4205 [Identities X] (x y z : X) : ((K x y)*(((K z (b z x))*y)*x)) = (x*((K z (b z x))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(((K z (b z x))*y)*x))) (e4204 x z y))) (e2881 x ((K z (b z x))*y)))
theorem e4206 [Identities X] (x y z : X) : ((T x y)*(T ((K z (b z x))*y) x)) = (x*((K z (b z x))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4205 x y z)) (e2759 x y ((K z (b z x))*y))))
theorem e4207 [Identities X] (x y z : X) : (T x ((K y (b y x))*z)) = (T x z) :=
  (e4203 (T x z) ((K y (b y x))*z) x (e4206 x z y))
theorem e4208 (x y z : X) : (s (x*(y*z)) (z*(T x (y*z)))) = (R y z (T x (y*z))) :=
  (Eq.symm (Eq.trans (e48 y z (T x (y*z))) (congrArg (fun j : X => (s j (z*(T x (y*z))))) (e23 (y*z) x))))
theorem e4209 [Identities X] (x y z : X) : (R (K x (b x y)) z (T y ((K x (b x y))*z))) = (s (y*((K x (b x y))*z)) (z*(T y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (y*((K x (b x y))*z)) (z*j))) (e4207 y x z))) (e4208 y (K x (b x y)) z)))
theorem e4210 [Identities X] (x y z : X) : (R (K x (b x y)) z (T y ((K x (b x y))*z))) = (s (y*((K x (b x y))*z)) (y*z)) :=
  (Eq.trans (e4209 x y z) (congrArg (fun j : X => (s (y*((K x (b x y))*z)) j)) (e23 z y)))
theorem e4211 [Identities X] (x y z : X) : (R (K x (b x y)) z (T y ((K x (b x y))*z))) = (K x (s (y*z) (y*(b (b x y) z)))) :=
  (Eq.trans (e4210 x y z) (Eq.symm (e3967 x y z (b x y))))
theorem e4212 [Identities X] (x y z : X) : (K x (s (y*z) (y*(b (b x y) z)))) = (R (K x (b x y)) z (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x (b x y)) z j)) (e4207 y x z))) (e4211 x y z)))
theorem e4213 [Identities X] (x y z u : X) : (K ((K x y)*z) (K x u)) = (K x (K u z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e2749 x y z u))) (e2588 z x u))
theorem e4214 [Identities X] (x y z u : X) : (K x (K y ((K x z)*u))) = (K x (K y u)) :=
  (Eq.trans (e2590 x y ((K x z)*u)) (e4213 x z u y))
theorem e4215 [Identities X] (x y z u : X) : (K x (K y (b (s z x) u))) = (K x (K y (b (b x z) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e3488 x z u))) (e4214 x y (b x z) (b (s z x) u))))
theorem e4216 [Identities X] (x y z : X) : ((K x y)*(K x (K z y))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2590 z y x))) (e3956 x y z))
theorem e4217 [Identities X] (x y z : X) : (K x (b (b y z) x)) = (K x (b z (y*x))) :=
  (Eq.trans (Eq.symm (e2440 x (b (b y z) x) y)) (e2897 x y z x))
theorem e4218 [Identities X] (x y : X) : (x*(T (b x y) y)) = (y*(K (s y x) y)) :=
  (Eq.trans (e2039 x y y) (congrArg (fun j : X => (y*j)) (Eq.symm (e2347 (s y x) y))))
theorem e4219 [Identities X] (x y : X) : (b x (y*(T (b y x) x))) = (K (s x y) x) :=
  (e117 x (K (s x y) x) (y*(T (b y x) x)) (Eq.symm (e4218 y x)))
theorem e4220 [Identities X] (x y : X) : (K (s x y) x) = (K (b y x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e2503 x y x)) (e4219 x y)))
theorem e4221 [Identities X] (x y z : X) : (K x (K (s y z) y)) = (K y (K x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e3349 y z x)) (e2585 y (s y z) x)))
theorem e4222 [Identities X] (x y z : X) : (K x (K (b y z) z)) = (K z (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4220 z y))) (e4221 x z y))
theorem e4223 [Identities X] (x y z : X) : ((K x (b y x))*(K x (K z y))) = (K x (T (b y x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (b y x))*j)) (e4222 z y x))) (e3956 x (b y x) z))
theorem e4224 [Identities X] (x y z u : X) : ((K x (b y (z*x)))*(K x (K u (b z y)))) = (K x (T (b (b z y) x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x (K u (b z y))))) (e4217 x z y))) (e4223 x (b z y) u))
theorem e4225 [Identities X] (x y z u w : X) : (L (T (K x (b (b y z) u)) w) u y) = (T (K x (b z (y*u))) w) :=
  (Eq.trans (e41 (K x (b (b y z) u)) w u y) (congrArg (fun j : X => (T j w)) (e2897 x y z u)))
theorem e4226 [Identities X] (x y z u w : X) : (L (T (K x (b (b y z) u)) w) u y) = (K x (T (b z (y*u)) w)) :=
  (Eq.trans (e4225 x y z u w) (Eq.symm (e2558 x (b z (y*u)) w)))
theorem e4227 [Identities X] (x y z u w : X) : (L (K x (T (b (b y z) u) w)) u y) = (K x (T (b z (y*u)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u y)) (Eq.symm (e2558 x (b (b y z) u) w)))) (e4226 x y z u w))
theorem e4228 [Identities X] (x y z u : X) : (K x (T (b (b y z) x) u)) = (K x (T (b z (y*x)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4227 x y z x u)) (e2440 x (T (b (b y z) x) u) y)))
theorem e4229 [Identities X] (x y z u : X) : ((K x (b y (z*x)))*(K x (K u (b z y)))) = (K x (T (b y (z*x)) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4224 x y z u))) (e4228 x z y u))
theorem e4230 [Identities X] (x y z u : X) : (K x (K y (b z (u*x)))) = (K x (K y (b u z))) :=
  (Eq.symm (e2 (K x (b z (u*x))) (K x (K y (b z (u*x)))) (K x (T (b z (u*x)) y)) (K x (K y (b u z))) (e4216 x (b z (u*x)) y) (e4229 x z u y)))
theorem e4231 [Identities X] (x y z : X) : (K x (s (1:X) (b y z))) = (K x (b z y)) :=
  (Eq.trans (e3178 x (b y z)) (e2484 x y z))
theorem e4232 [Identities X] (x y z : X) : (K x (K y (s (1:X) z))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e3352 x y z))) (e3335 x y z))
theorem e4233 [Identities X] (x y z u : X) : (K x (K y (b z u))) = (K x (K y (b u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4231 y u z))) (e4232 x y (b u z)))
theorem e4234 [Identities X] (x y z u : X) : (K x (K y (b (z*x) u))) = (K x (K y (b z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4230 x y u z)) (e4233 x y u (z*x))))
theorem e4235 [Identities X] (x y z u : X) : (K x (K y (b (s z x) u))) = (K x (K y (b z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (b j u)))) (e17 z x))) (e4234 x y (s z x) u)))
theorem e4236 [Identities X] (x y z u : X) : (K x (K y (b (b x z) u))) = (K x (K y (b z u))) :=
  (Eq.trans (Eq.symm (e4215 x y z u)) (e4235 x y z u))
theorem e4237 [Identities X] (x y z u : X) : ((K x y)*(K x (K y (b z u)))) = (K x (T y (b (b x z) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e4236 x y z u))) (e3968 x y (b (b x z) u)))
theorem e4238 [Identities X] (x y z u : X) : (K x (T y (b (b x z) u))) = (K x (T y (b z u))) :=
  (Eq.trans (Eq.symm (e4237 x y z u)) (e3968 x y (b z u)))
theorem e4239 [Identities X] (x y z u : X) : (K x (T y (L z u x))) = (K (x*(K z x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (x*j) y)) (e3737 z u x))) (e2969 x (L z u x) y)))
theorem e4240 [Identities X] (x y z u : X) : (K x (T y (L z u x))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4239 x y z u))) (e2969 x z y))
theorem e4241 [Identities X] (x y z u : X) : (K x (T y (b (b x z) u))) = (K x (T y (b z (x*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y j))) (e215 x z u))) (e4240 x y (b (b x z) u) (b x z))))
theorem e4242 [Identities X] (x y z u : X) : (K x (T y (b z (x*u)))) = (K x (T y (b z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4238 x y z u)) (e4241 x y z u)))
theorem e4243 [Identities X] (x y z u : X) : (K x (T y (b z (b x u)))) = (K x (T y (b z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T y (b z j)))) (e3 x u))) (e4242 x y z (b x u))))
theorem e4244 [Identities X] (x y z u : X) : ((T (R x y (T z y)) u)*(z*y)) = (((T x u)*y)*(T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (R x y (T z y)) u)*j)) (e23 y z))) (e359 x y (T z y) u))
theorem e4245 [Identities X] (x y z : X) : ((T (R x y (T x y)) z)*(x*y)) = ((x*y)*(T (T x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T j z)*(x*y))) (e2289 x y x))) (e174 (x*y) (T x y) z))
theorem e4246 [Identities X] (x y z : X) : (((T x y)*z)*(T x z)) = ((x*z)*(T (T x z) y)) :=
  (Eq.trans (Eq.symm (e4244 x z x y)) (e4245 x z y))
theorem e4247 [Identities X] (x y : X) : (((T x (x*y))*y)*(T x y)) = ((T x y)*(x*y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4246 x (x*y) y))) (e23 (x*y) (T x y)))
theorem e4248 [Identities X] (x y : X) : (T ((T x (x*y))*y) (T x y)) = (x*y) :=
  (e25 (T x y) (x*y) ((T x (x*y))*y) (Eq.symm (e4247 x y)))
theorem e4249 [Identities X] (x y : X) : (T (s (T (x*y) x) y) (x*y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*y))) (e2288 x y))) (e53 (x*y) x))
theorem e4250 [Identities X] (x y : X) : (T (s (T (R x y (b y (1:X))) (x*y)) (b y (1:X))) ((x*y)*(b y (1:X)))) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (T j (x*y)) (b y (1:X))) ((x*y)*(b y (1:X))))) (e314 x y))) (e4249 (x*y) (b y (1:X))))
theorem e4251 [Identities X] (x y : X) : (T (s (T (R x y (b y (1:X))) (x*y)) (b y (1:X))) (R x y (b y (1:X)))) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s (T (R x y (b y (1:X))) (x*y)) (b y (1:X))) j)) (e314 x y))) (e4250 x y))
theorem e4252 [Identities X] (x y : X) : (T ((T x (x*y))*y) (R x y (b y (1:X)))) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (R x y (b y (1:X))))) (e1101 x y (x*y)))) (e4251 x y))
theorem e4253 [Identities X] (x y z : X) : (T (T ((T x (x*y))*y) z) (R x y (b y (1:X)))) = (T (x*y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e4252 x y))) (e63 ((T x (x*y))*y) (R x y (b y (1:X))) z)))
theorem e4254 [Identities X] (x y : X) : (T (x*y) (R x y (b y (1:X)))) = (T (x*y) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (R x y (b y (1:X))))) (e4248 x y))) (e4253 x y (T x y)))
theorem e4255 [Identities X] (x y : X) : (T ((s x y)*y) (T (s x y) y)) = (T x (R (s x y) y (b y (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (R (s x y) y (b y (1:X))))) (e17 x y))) (e4254 (s x y) y)))
theorem e4256 [Identities X] (x y : X) : (T ((s x y)*y) (T (s x y) y)) = (T x (x*(b y (1:X)))) :=
  (Eq.trans (e4255 x y) (congrArg (fun j : X => (T x j)) (e910 x y)))
theorem e4257 [Identities X] (x y : X) : (T x (T (s x y) y)) = (T x (x*(b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (T (s x y) y))) (e17 x y))) (e4256 x y))
theorem e4258 [Identities X] (x y : X) : (T x (x*(b y (1:X)))) = (T x (b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e43 x y))) (e4257 x y)))
theorem e4259 [Identities X] (x y z : X) : (T (T x (x*y)) z) = (T (T x z) (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e2674 x y))) (e63 x (y*x) z))
theorem e4260 [Identities X] (x y z : X) : (T (T x y) ((b z (1:X))*x)) = (T (T x (b z x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e4258 x z))) (e4259 x (b z (1:X)) y)))
theorem e4261 [Identities X] (x y z : X) : (T (T x y) ((b z (1:X))*x)) = (T (T x y) (b z x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4260 x y z))) (e63 x (b z x) y))
theorem e4262 [Identities X] (x y z u : X) : (R (T x y) z (K x u)) = (T x y) :=
  (Eq.trans (e55 x y z (K x u)) (congrArg (fun j : X => (T j y)) (e2464 x z u)))
theorem e4263 (x y z u : X) : (s (((x*y)*z)*u) ((y*z)*u)) = (R (R x y z) (y*z) u) :=
  (Eq.symm (Eq.trans (e48 (R x y z) (y*z) u) (congrArg (fun j : X => (s (j*u) ((y*z)*u))) (e72 x y z))))
theorem e4264 [Identities X] (x y z u : X) : (s ((x*y)*(T z u)) ((y*z)*(K z u))) = (R (R x y z) (y*z) (K z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((y*z)*(K z u)))) (e2442 (x*y) z u))) (e4263 x y z (K z u)))
theorem e4265 [Identities X] (x y z u : X) : (R (R x y z) (y*z) (K z u)) = (s ((x*y)*(T z u)) (y*(T z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((x*y)*(T z u)) j)) (e2442 y z u))) (e4264 x y z u)))
theorem e4266 [Identities X] (x y z u : X) : (R (R x y z) (y*z) (K z u)) = (R x y (T z u)) :=
  (Eq.symm (Eq.trans (e48 x y (T z u)) (Eq.symm (e4265 x y z u))))
theorem e4267 [Identities X] (x y z u : X) : (R (R x (y*z) (K z u)) y z) = (R x y (T z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4266 x y z u)) (e547 x y z (y*z) (K z u))))
theorem e4268 [Identities X] (x y z u : X) : (R (T x y) z (T x u)) = (R (T x y) z x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z x)) (e4262 x y (z*x) u))) (e4267 (T x y) z x u)))
theorem e4269 [Identities X] (x y z u : X) : (K x (R (T y z) u y)) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4268 y z u z))) (e3456 x (T y z) u))
theorem e4270 [Identities X] (x y z u : X) : (K x (T (R y z y) u)) = (K x (T y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e55 y u z y))) (e4269 x y u z))
theorem e4271 [Identities X] (x y z u : X) : (K x (T (T y (y*z)) u)) = (K x (T (T y z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j u))) (e2677 y z))) (e4270 x (T y (y*z)) z u)))
theorem e4272 [Identities X] (x y z u : X) : (K x (T (T y z) (u*y))) = (K x (T (T y u) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4259 y u z))) (e4271 x y u z))
theorem e4273 [Identities X] (x y z u : X) : (K x (T (T y z) (u*y))) = (K x (T (T y z) u)) :=
  (Eq.trans (e4272 x y z u) (congrArg (fun j : X => (K x j)) (e63 y u z)))
theorem e4274 [Identities X] (x y z u : X) : (K x (T (T y z) (b u (1:X)))) = (K x (T (T y z) (b u y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4261 y z u))) (e4273 x y z (b u (1:X)))))
theorem e4275 [Identities X] (x y z u : X) : (K x (T (T y z) (b u y))) = (K x (T (T y z) u)) :=
  (Eq.trans (Eq.symm (e4274 x y z u)) (e3362 x (T y z) u))
theorem e4276 [Identities X] (x y z u : X) : (K x (T (T (b x y) z) (b u y))) = (K x (T (T (b x y) z) u)) :=
  (Eq.trans (Eq.symm (e4243 x (T (b x y) z) u y)) (e4275 x (b x y) z u))
theorem e4277 [Identities X] (x y z u : X) : (K x (T (T (b x y) z) (b y u))) = (K x (T (T (b x y) z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4276 x y z u)) (e3363 x (T (b x y) z) u y)))
theorem e4278 [Identities X] (x y z u : X) : (K x (T (T (b x y) z) (y*u))) = (K x (T (T (b x y) z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (T (b x y) z) j))) (e9 y u))) (e4277 x y z (y*u))))
theorem e4279 [Identities X] (x y z : X) : (L (K x (T (T (b x y) z) z)) z y) = (s (y*((K x (b x y))*z)) (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z y)) (e4278 x y z z))) (e3960 x (b x y) z y))
theorem e4280 [Identities X] (x y z : X) : (s (x*((K y (b y x))*z)) (x*z)) = (L (K y (b y x)) z x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z x)) (e3181 y (b y x) z))) (e4279 y x z)))
theorem e4281 [Identities X] (x y z : X) : (K x (s (y*z) (y*(b (b x y) z)))) = (L (K x (b x y)) z y) :=
  (Eq.trans (Eq.symm (Eq.symm (e3967 x y z (b x y)))) (e4280 y x z))
theorem e4282 [Identities X] (x y z : X) : (R (K x (b x y)) z (T y z)) = (L (K x (b x y)) z y) :=
  (Eq.trans (Eq.symm (e4212 x y z)) (e4281 x y z))
theorem e4283 [Identities X] (x y z : X) : (R x y (T z y)) = (R x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e3017 (R x y z) y z)) (e4266 x y z y)))
theorem e4284 [Identities X] (x y z : X) : (R (K x (b x y)) z y) = (L (K x (b x y)) z y) :=
  (Eq.symm (Eq.trans (Eq.symm (e4282 x y z)) (e4283 (K x (b x y)) z y)))
theorem e4285 [Identities X] (x y z : X) : (L (K x (b x y)) z y) = (K x (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4202 x y z)) (e4284 x y z)))
theorem e4286 [Identities X] (x y : X) : (b x (y*(s x y))) = (K y (b y x)) :=
  (Eq.trans (e205 x y) (e3189 y x))
theorem e4287 [Identities X] (x y z u : X) : (b (x*(y*z)) ((x*y)*(u*(s (L z y x) u)))) = (L (K u (b u (L z y x))) (L z y x) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (L z y x) (x*y))) (e4286 (L z y x) u))) (e3506 z y x (u*(s (L z y x) u)))))
theorem e4288 [Identities X] (x y z u : X) : (b (x*(y*z)) ((x*y)*(L (u*(s z u)) y x))) = (L (K u (b u (L z y x))) (L z y x) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*z)) ((x*y)*j))) (Eq.symm (e4154 u z y x)))) (e4287 x y z u))
theorem e4289 [Identities X] (x y z u : X) : (L (K x (b x (L y z u))) (L y z u) (u*z)) = (b (u*(z*y)) (u*(z*(x*(s y x))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (u*(z*y)) j)) (e37 u z (x*(s y x))))) (e4288 u z y x)))
theorem e4290 [Identities X] (x y z u : X) : (b (x*(y*z)) (x*(y*(u*(s z u))))) = (K u (b u (L z y x))) :=
  (Eq.trans (Eq.symm (e4289 u z y x)) (e3007 u (L z y x) (x*y)))
theorem e4291 [Identities X] (x y z u : X) : (L (L (K x (b x y)) y z) (z*y) u) = (b (u*(z*y)) (u*(z*(x*(s y x))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (u*(z*y)) (u*(z*j)))) (e3195 y x))) (e1800 u z y (K x (b x y)))))
theorem e4292 [Identities X] (x y z u : X) : (b (x*(y*z)) (x*(y*(u*(s z u))))) = (L (K u (b u z)) (y*z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (y*z) x)) (e3007 u z y))) (e4291 u z y x)))
theorem e4293 [Identities X] (x y z u : X) : (L (K x (b x y)) (z*y) u) = (K x (b x (L y z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e4290 u z y x)) (e4292 u z y x)))
theorem e4294 [Identities X] (x y z : X) : (K x (b x (L y z y))) = (K x (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4285 x y (z*y))) (e4293 x y z y)))
theorem e4295 [Identities X] (x y z : X) : (K x (b x (b (b y z) z))) = (K x (b x (T y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b x j))) (e3875 y z))) (e4294 x (b (b y z) z) (b (T y z) z))))
theorem e4296 [Identities X] (x y z : X) : (K x (b (b y z) (b x z))) = (K x (b x (T y z))) :=
  (Eq.trans (e3449 x (b y z) z) (e4295 x y z))
theorem e4297 [Identities X] (x y z : X) : (b x (s ((b y (x*z))*y) z)) = (K (b (s y z) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3914 y z x))) (e2503 x (s y z) y))
theorem e4298 [Identities X] (x y z : X) : (b x (b y ((b z (y*x))*z))) = (K (b (s z y) x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3913 z x y))) (e4297 x z y))
theorem e4299 [Identities X] (x y z : X) : (b x (b y ((b z (y*x))*z))) = (K (b (b y z) x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3917 y z x))) (e2503 x (b y z) z))
theorem e4300 [Identities X] (x y z : X) : (K (b (s x y) z) x) = (K (b (b y x) z) x) :=
  (Eq.trans (Eq.symm (e4298 z y x)) (e4299 z y x))
theorem e4301 [Identities X] (x y z u : X) : (L (K (b (b x y) (b z u)) y) (b z u) z) = (K (b (z*(s y x)) u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b z u) z)) (e4300 y x (b z u)))) (e2821 (s y x) z u y))
theorem e4302 [Identities X] (x y z u : X) : (K (b (x*(s y z)) u) y) = (K (b (x*(b z y)) u) y) :=
  (Eq.trans (Eq.symm (e4301 z y x u)) (e2821 (b z y) x u y))
theorem e4303 [Identities X] (x y z : X) : (K (b (x*(s y x)) z) y) = (K (b y z) y) :=
  (Eq.trans (e4302 x y x z) (congrArg (fun j : X => (K (b j z) y)) (e3 x y)))
theorem e4304 [Identities X] (x y z : X) : (K (b (x*(s y x)) (y*z)) y) = (K ((K (b x y) x)*z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e3922 x y z))) (e3737 ((K (b x y) x)*z) (K x (b x y)) y))
theorem e4305 [Identities X] (x y z : X) : (K (b x (x*y)) x) = (K ((K (b z x) z)*y) x) :=
  (Eq.trans (Eq.symm (e4303 z x (x*y))) (e4304 z x y))
theorem e4306 [Identities X] (x y z : X) : (K ((K (b x y) x)*z) y) = (K z y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e9 y z))) (e4305 y z x)))
theorem e4307 [Identities X] (x y z : X) : (((K (b x y) x)*z)*(K z y)) = (T ((K (b x y) x)*z) y) :=
  (Eq.symm (Eq.trans (e2349 ((K (b x y) x)*z) y) (congrArg (fun j : X => (((K (b x y) x)*z)*j)) (e4306 x y z))))
theorem e4308 [Identities X] (x y z : X) : (T ((K (b x y) x)*z) y) = ((K (b x y) x)*(T z y)) :=
  (Eq.trans (Eq.symm (e4307 x y z)) (e2442 (K (b x y) x) z y))
theorem e4309 [Identities X] (x y z : X) : (T ((K (b x (y*x)) x)*z) (y*x)) = ((K (T y x) x)*(T z (y*x))) :=
  (Eq.trans (e4308 x (y*x) z) (congrArg (fun j : X => ((K j x)*(T z (y*x)))) (Eq.symm (e13 y x))))
theorem e4310 [Identities X] (x y z : X) : (T ((K (b x (y*x)) x)*z) (y*x)) = ((K y x)*(T z (y*x))) :=
  (Eq.trans (e4309 x y z) (congrArg (fun j : X => (j*(T z (y*x)))) (e3901 y x)))
theorem e4311 [Identities X] (x y z : X) : (T ((K (T x y) y)*z) (x*y)) = ((K x y)*(T z (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((K j y)*z) (x*y))) (Eq.symm (e13 x y)))) (e4310 y x z))
theorem e4312 [Identities X] (x y z : X) : (T ((K x y)*z) (x*y)) = ((K x y)*(T z (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*z) (x*y))) (e3901 x y))) (e4311 x y z))
theorem e4313 [Identities X] (x y z : X) : (T (x*(K y z)) (z*y)) = ((T x (z*y))*(K y z)) :=
  (Eq.symm (e2699 z y x (z*y) (T (x*(K y z)) (z*y)) (e4312 z y (x*(K y z)))))
theorem e4314 [Identities X] (x y z : X) : ((x*(y*z))*(L (K z y) (T x (y*z)) (y*z))) = ((y*z)*(T (x*(K z y)) (y*z))) :=
  (Eq.trans (e494 x (y*z) (K z y)) (congrArg (fun j : X => ((y*z)*j)) (Eq.symm (e4313 x z y))))
theorem e4315 [Identities X] (x y z u : X) : ((x*(y*z))*u) = ((y*z)*(T (x*(K z y)) (y*z))) → (L (K z y) (T x (y*z)) (y*z)) = u :=
  fun h1 => (e24 (x*(y*z)) (L (K z y) (T x (y*z)) (y*z)) u (Eq.trans (e4314 x y z) (Eq.symm h1)))
theorem e4316 [Identities X] (x y : X) : ((s (1:X) x)*((b x y)*x)) = (T ((s (1:X) x)*y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e428 x y))) (e1224 (b x y) x)))
theorem e4317 [Identities X] (x y : X) : (K ((s (1:X) x)*(y*x)) x) = (K (T y x) x) :=
  (Eq.trans (e3293 x (y*x)) (congrArg (fun j : X => (K j x)) (Eq.symm (e13 y x))))
theorem e4318 [Identities X] (x y : X) : (K (T ((s (1:X) x)*y) x) x) = (K (T (b x y) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e4316 x y))) (e4317 x (b x y)))
theorem e4319 [Identities X] (x y : X) : (K (T ((K x (b x (1:X)))*y) x) x) = (K (T y x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (Eq.symm (e2116 x y)))) (e3291 x (T y x)))
theorem e4320 [Identities X] (x y : X) : (K (T ((s (1:X) x)*y) x) x) = (K (T ((b x (1:X))*y) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T j x) x)) (e1817 x y))) (e4319 x ((b x (1:X))*y)))
theorem e4321 [Identities X] (x y : X) : (K (T ((b x (1:X))*y) x) x) = (K (T (b x y) x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e4318 x y)) (e4320 x y)))
theorem e4322 [Identities X] (x y : X) : (b (K (T (b x y) x) x) (1:X)) = (K x ((b x (1:X))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e4321 x y))) (e1931 ((b x (1:X))*y) x))
theorem e4323 [Identities X] (x y : X) : (K x ((b x (1:X))*y)) = (K x (b x y)) :=
  (Eq.trans (Eq.symm (e4322 x y)) (e1931 (b x y) x))
theorem e4324 [Identities X] (x y : X) : ((x*(b y (1:X)))*(b (b y (1:X)) (1:X))) = ((x*(s (1:X) y))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b y (1:X)) (1:X)))) (e832 x y))) (e858 (x*(s (1:X) y)) y))
theorem e4325 [Identities X] (x y : X) : ((x*(b y (1:X)))*(K y (b y (1:X)))) = (x*(s (1:X) y)) :=
  (e16 (x*(s (1:X) y)) y ((x*(b y (1:X)))*(b (b y (1:X)) (1:X))) ((x*(b y (1:X)))*(K y (b y (1:X)))) (Eq.symm (e4324 x y)) (e864 (x*(b y (1:X))) y))
theorem e4326 [Identities X] (x y : X) : ((s x (b y (1:X)))*(s (1:X) y)) = (x*(K y (b y (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (b y (1:X))))) (e17 x (b y (1:X))))) (e4325 (s x (b y (1:X))) y)))
theorem e4327 [Identities X] (x y z : X) : (s (x*(s y z)) (b z y)) = ((s x (b z y))*(s y z)) :=
  (Eq.symm (e16 (s (x*(s y z)) (b z y)) (b z y) (((s x (b z y))*(b z y))*(s y z)) ((s x (b z y))*(s y z)) (e401 x (s y z) (b z y) (b z y)) (e720 (s x (b z y)) y z)))
theorem e4328 [Identities X] (x y z : X) : (x*(T (K (b y (1:X)) y) z)) = ((K (b y (1:X)) y)*x) :=
  (Eq.symm (Eq.trans (e579 y x) (congrArg (fun j : X => (x*j)) (Eq.symm (e1113 y z)))))
theorem e4329 [Identities X] (x y : X) : (T ((s x y)*(T y x)) y) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (Eq.symm (e731 x y)))) (e53 y x))
theorem e4330 [Identities X] (x y : X) : (T (x*(T y (x*y))) y) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (j*(T y (x*y))) y)) (e15 x y))) (e4329 (x*y) y))
theorem e4331 [Identities X] (x y : X) : (T ((K (b x (1:X)) x)*y) (K (b x (1:X)) x)) = (y*(K (b x (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K (b x (1:X)) x))) (e4328 y x (y*(K (b x (1:X)) x))))) (e4330 y (K (b x (1:X)) x)))
theorem e4332 [Identities X] (x y : X) : (T ((b x (1:X))*y) (K (b x (1:X)) x)) = (((s (1:X) x)*y)*(K (b x (1:X)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K (b x (1:X)) x))) (e1861 x y))) (e4331 x ((s (1:X) x)*y)))
theorem e4333 [Identities X] (x y : X) : (T ((b x (1:X))*y) (K (b x (1:X)) x)) = ((s (1:X) x)*(y*(K (b x (1:X)) x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e4332 x y))) (e1819 x y))
theorem e4334 [Identities X] (x y : X) : (T ((b x (1:X))*(s y (b x (1:X)))) (K (b x (1:X)) x)) = ((s (1:X) x)*(s y (s (1:X) x))) :=
  (Eq.trans (e4333 x (s y (b x (1:X)))) (congrArg (fun j : X => ((s (1:X) x)*j)) (e723 y x)))
theorem e4335 [Identities X] (x y : X) : (b (x*(K y (b y (1:X)))) (x*(T y (b y (1:X))))) = y :=
  (e117 (x*(K y (b y (1:X)))) y (x*(T y (b y (1:X)))) (e3285 x y))
theorem e4336 [Identities X] (x y : X) : (b (x*(K y (b y (1:X)))) (x*(T y (b y (1:X))))) = (L y (K y (b y (1:X))) x) :=
  (Eq.symm (Eq.trans (e30 y (K y (b y (1:X))) x) (congrArg (fun j : X => (b (x*(K y (b y (1:X)))) (x*j))) (e1457 y))))
theorem e4337 [Identities X] (x y : X) : (L x (K x (b x (1:X))) y) = x :=
  (Eq.symm (Eq.trans (Eq.symm (e4335 y x)) (e4336 y x)))
theorem e4338 [Identities X] (x y : X) : (L (s (1:X) x) (K (b x (1:X)) x) y) = (s (1:X) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (s (1:X) x) j y)) (e149 x))) (e4337 (s (1:X) x) y))
theorem e4339 [Identities X] (x y : X) : (T (b x (1:X)) (y*(K (b x (1:X)) x))) = (T (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (1:X)) (y*j))) (e374 x))) (e903 (b x (1:X)) y))
theorem e4340 [Identities X] (x y : X) : (L (T (b x (1:X)) y) x (b x (1:X))) = (T (s (1:X) x) y) :=
  (Eq.trans (e41 (b x (1:X)) y x (b x (1:X))) (congrArg (fun j : X => (T j y)) (e599 x)))
theorem e4341 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(T (s (1:X) x) y)) = ((b x (1:X))*(x*(T (b x (1:X)) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e4340 x y))) (e601 x (T (b x (1:X)) y)))
theorem e4342 [Identities X] (x y : X) : (x*((b y (1:X))*(y*(T (b y (1:X)) (x*(K (b y (1:X)) y)))))) = ((L (s (1:X) y) (K (b y (1:X)) y) x)*(x*(K (b y (1:X)) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e4341 y (x*(K (b y (1:X)) y))))) (e3085 x (K (b y (1:X)) y) (s (1:X) y)))
theorem e4343 [Identities X] (x y : X) : ((L (s (1:X) x) (K (b x (1:X)) x) y)*(y*(K (b x (1:X)) x))) = (y*((b x (1:X))*(x*(T (b x (1:X)) y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*((b x (1:X))*(x*j)))) (e4339 x y))) (e4342 y x)))
theorem e4344 [Identities X] (x y : X) : (x*((b y (1:X))*(y*(T (b y (1:X)) x)))) = ((s (1:X) y)*(x*(K (b y (1:X)) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*(K (b y (1:X)) y)))) (e4338 y x))) (e4343 y x)))
theorem e4345 [Identities X] (x y : X) : (x*((b y (1:X))*(y*(T (b y (1:X)) x)))) = (T ((b y (1:X))*x) (K (b y (1:X)) y)) :=
  (Eq.trans (e4344 x y) (Eq.symm (e4333 y x)))
theorem e4346 [Identities X] (x y : X) : (b x ((s x (b y (1:X)))*((b y (1:X))*(y*(T (b y (1:X)) (s x (b y (1:X)))))))) = (K (s (1:X) y) (s x (b y (1:X)))) :=
  (Eq.trans (e3768 x (b y (1:X)) (y*(T (b y (1:X)) (s x (b y (1:X)))))) (e1139 y (s x (b y (1:X)))))
theorem e4347 [Identities X] (x y : X) : (b x (T ((b y (1:X))*(s x (b y (1:X)))) (K (b y (1:X)) y))) = (K (s (1:X) y) (s x (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e4345 (s x (b y (1:X))) y))) (e4346 x y))
theorem e4348 [Identities X] (x y : X) : (b x ((s (1:X) y)*(s x (s (1:X) y)))) = (K (s (1:X) y) (s x (b y (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e4334 y x))) (e4347 x y))
theorem e4349 [Identities X] (x y : X) : (T (K x y) x) = (K (b (b x (1:X)) (1:X)) y) :=
  (Eq.symm (Eq.trans (e1141 x y) (Eq.symm (e1888 x y))))
theorem e4350 [Identities X] (x y : X) : (x*(K (b (b x (1:X)) (1:X)) y)) = ((K x y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e4349 x y))) (e23 x (K x y)))
theorem e4351 [Identities X] (x y : X) : ((K (s (1:X) x) y)*(s (1:X) x)) = ((s (1:X) x)*(K (b x (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*(K (b j (1:X)) y))) (e97 (1:X) x))) (e4350 (s (1:X) x) y)))
theorem e4352 [Identities X] (x y : X) : (T (x*(T (b x (1:X)) y)) (b x (1:X))) = (b (b x (1:X)) (T (b x (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b x (1:X)))) (e1129 x y))) (e43 (T (b x (1:X)) y) (b x (1:X))))
theorem e4353 [Identities X] (x y : X) : (b (s (1:X) x) (b (b (s (1:X) x) (1:X)) (T (b (s (1:X) x) (1:X)) y))) = (x*(T (b x (T (b (s (1:X) x) (1:X)) y)) (b (s (1:X) x) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (e4352 (s (1:X) x) y))) (e3276 x (T (b (s (1:X) x) (1:X)) y) (b (s (1:X) x) (1:X))))
theorem e4354 [Identities X] (x y : X) : (x*(T (b x (T (b (s (1:X) x) (1:X)) y)) (b (s (1:X) x) (1:X)))) = (b (s (1:X) x) (b x (T (b (s (1:X) x) (1:X)) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) (b j (T (b (s (1:X) x) (1:X)) y)))) (e97 (1:X) x))) (e4353 x y)))
theorem e4355 [Identities X] (x y : X) : (x*(T (b x (T (b (s (1:X) x) (1:X)) y)) (b (s (1:X) x) (1:X)))) = (b (s (1:X) x) (b x (T x y))) :=
  (Eq.trans (e4354 x y) (congrArg (fun j : X => (b (s (1:X) x) (b x (T j y)))) (e97 (1:X) x)))
theorem e4356 [Identities X] (x y : X) : (x*(T (b x (T x y)) (b (s (1:X) x) (1:X)))) = (b (s (1:X) x) (b x (T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T (b x (T j y)) (b (s (1:X) x) (1:X))))) (e97 (1:X) x))) (e4355 x y))
theorem e4357 [Identities X] (x y : X) : (b (s (1:X) x) (b x (T x y))) = (x*(T (b x (T x y)) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T (b x (T x y)) j))) (e97 (1:X) x))) (e4356 x y)))
theorem e4358 [Identities X] (x y : X) : (b (s (1:X) x) (b x (T x y))) = ((b x (T x y))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e4357 x y))) (e23 x (b x (T x y))))
theorem e4359 [Identities X] (x y : X) : ((b x (T x (R y x (b (y*x) x))))*x) = (b (s (1:X) x) (b x (x*(K x y)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) (b x j))) (e1171 x y))) (e4358 x (R y x (b (y*x) x)))))
theorem e4360 [Identities X] (x y : X) : ((b x (T x (R y x (b (y*x) x))))*x) = (b (s (1:X) x) (K x y)) :=
  (Eq.trans (e4359 x y) (congrArg (fun j : X => (b (s (1:X) x) j)) (e9 x (K x y))))
theorem e4361 [Identities X] (x y : X) : ((b x (x*(K x y)))*x) = (b (s (1:X) x) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x j)*x)) (e1171 x y))) (e4360 x y))
theorem e4362 [Identities X] (x y : X) : (b (s (1:X) x) (K x y)) = ((K x y)*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e9 x (K x y)))) (e4361 x y)))
theorem e4363 [Identities X] (x y : X) : (b x ((K x (b x (1:X)))*y)) = (b (s (1:X) (s (1:X) x)) y) :=
  (e874 (K x (b x (1:X))) (s (1:X) (s (1:X) x)) y x (b (s (1:X) (s (1:X) x)) y) (e1470 x (b (s (1:X) (s (1:X) x)) y)))
theorem e4364 [Identities X] (x y : X) : (b x ((K x (b x (1:X)))*y)) = ((K x (b x (1:X)))*(b x y)) :=
  (e117 x ((K x (b x (1:X)))*(b x y)) ((K x (b x (1:X)))*y) (e649 x y))
theorem e4365 [Identities X] (x y : X) : ((K x (b x (1:X)))*(b x y)) = (b (s (1:X) (s (1:X) x)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (e4363 x y)) (e4364 x y)))
theorem e4366 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(b (s (1:X) (s (1:X) x)) y)) = (b x y) :=
  (e1824 x (b x y) (b (s (1:X) (s (1:X) x)) y) (e4365 x y))
theorem e4367 [Identities X] (x y : X) : ((K (b x (1:X)) x)*((K (s (1:X) x) y)*(s (1:X) x))) = (b x (K (s (1:X) x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e4362 (s (1:X) x) y))) (e4366 x (K (s (1:X) x) y)))
theorem e4368 [Identities X] (x y : X) : ((K (b x (1:X)) x)*((s (1:X) x)*(K (b x (1:X)) y))) = (b x (K (s (1:X) x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e4351 x y))) (e4367 x y))
theorem e4369 [Identities X] (x y : X) : ((b x (1:X))*(K (b x (1:X)) y)) = (b x (K (s (1:X) x) y)) :=
  (Eq.trans (Eq.symm (e1861 x (K (b x (1:X)) y))) (e4368 x y))
theorem e4370 [Identities X] (x y : X) : ((b x (K (s (1:X) x) y))*(b (b x (1:X)) (1:X))) = (K (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b x (1:X)) (1:X)))) (e4369 x y))) (e1322 (b x (1:X)) y))
theorem e4371 [Identities X] (x y : X) : ((b x (b y ((s (1:X) x)*(s y (s (1:X) x)))))*(b (b x (1:X)) (1:X))) = (K (b x (1:X)) (s y (s (1:X) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x j)*(b (b x (1:X)) (1:X)))) (Eq.symm (e205 y (s (1:X) x))))) (e4370 x (s y (s (1:X) x))))
theorem e4372 [Identities X] (x y : X) : ((b x (K (s (1:X) x) (s y (b x (1:X)))))*(b (b x (1:X)) (1:X))) = (K (b x (1:X)) (s y (s (1:X) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x j)*(b (b x (1:X)) (1:X)))) (e4348 y x))) (e4371 x y))
theorem e4373 [Identities X] (x y : X) : (K (b x (1:X)) (s y (s (1:X) x))) = (K (b x (1:X)) (s y (b x (1:X)))) :=
  (Eq.trans (Eq.symm (e4372 x y)) (e4370 x (s y (b x (1:X)))))
theorem e4374 [Identities X] (x y : X) : (K (b x (1:X)) (s (y*(s (1:X) x)) (b x (1:X)))) = (K (b x (1:X)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (1:X)) j)) (e15 y (s (1:X) x)))) (e4373 x (y*(s (1:X) x)))))
theorem e4375 [Identities X] (x y : X) : (K (b x (1:X)) ((s y (b x (1:X)))*(s (1:X) x))) = (K (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (1:X)) j)) (e4327 y (1:X) x))) (e4374 x y))
theorem e4376 [Identities X] (x y : X) : (K (b x (1:X)) (y*(K x (b x (1:X))))) = (K (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (1:X)) j)) (e4326 y x))) (e4375 x y))
theorem e4377 [Identities X] (x y : X) : (K (b x (1:X)) ((b (b x (1:X)) (1:X))*y)) = (K (b x (1:X)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (1:X)) j)) (e945 x y))) (e4376 x (x*y)))
theorem e4378 [Identities X] (x y : X) : (K (b x (1:X)) (b (b x (1:X)) y)) = (K (b x (1:X)) (x*y)) :=
  (Eq.trans (Eq.symm (e4323 (b x (1:X)) y)) (e4377 x y))
theorem e4379 [Identities X] (x y z : X) : (K (s x (y*x)) z) = (K (b y (1:X)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j (1:X)) z)) (e15 y x))) (e2940 (y*x) x z)))
theorem e4380 [Identities X] (x y : X) : (s x (s x y)) = (y*(K (s x y) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (s x y))) (e17 x y))) (e2350 (s x y) y))
theorem e4381 [Identities X] (x y : X) : ((x*y)*(K (s y (x*y)) (x*y))) = (s y (R (s (1:X) x) x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s y j)) (Eq.symm (e293 x y)))) (e4380 y (x*y))))
theorem e4382 [Identities X] (x y : X) : ((x*y)*(K (b x (1:X)) (x*y))) = (s y (R (s (1:X) x) x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e4379 y x (x*y)))) (e4381 x y))
theorem e4383 [Identities X] (x y : X) : ((x*y)*(K (b x (1:X)) (b (b x (1:X)) y))) = (s y (R (s (1:X) x) x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e4378 x y)))) (e4382 x y))
theorem e4384 [Identities X] (x y z : X) : (s x (R (s (1:X) y) y x)) = ((y*x)*z) → (K (b y (1:X)) (b (b y (1:X)) x)) = z :=
  fun h1 => (e24 (y*x) (K (b y (1:X)) (b (b y (1:X)) x)) z (Eq.trans (e4383 y x) h1))
theorem e4385 (x y z : X) : (s x (b y x)) = (s z (b y z)) :=
  (e16 (s z (b y z)) (1:X) (y*(1:X)) (s x (b y x)) (e569 z y (1:X)) (e569 x y (1:X)))
theorem e4386 [Identities X] (x y z : X) : (K (b ((b x (1:X))*y) y) z) = (T (K x z) y) :=
  (Eq.trans (Eq.symm (e2947 (b x (1:X)) y z)) (e2532 x y z))
theorem e4387 [Identities X] (x y : X) : (T (K x (b x y)) y) = (K x (b x y)) :=
  (e1 y (K x (b x y)) (e3929 y x))
theorem e4388 [Identities X] (x y : X) : (T (K x ((b x (1:X))*y)) y) = (K x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (Eq.symm (e4323 x y)))) (e4387 x y))
theorem e4389 [Identities X] (x y : X) : (K (b ((b x (1:X))*y) y) ((b x (1:X))*y)) = (K x (b x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e4386 x y ((b x (1:X))*y)))) (e4388 x y))
theorem e4390 [Identities X] (x y : X) : ((x*y)*(K (b (x*y) y) (x*y))) = (s y (R (s (1:X) x) x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s y j)) (Eq.symm (e293 x y)))) (e2236 y (x*y))))
theorem e4391 [Identities X] (x y : X) : (s x (R (s (1:X) (b y (1:X))) (b y (1:X)) x)) = (((b y (1:X))*x)*(K y (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((b y (1:X))*x)*j)) (e4389 y x))) (e4390 (b y (1:X)) x)))
theorem e4392 [Identities X] (x y z : X) : (s x (R (s y (b z y)) (b z (1:X)) x)) = (((b z (1:X))*x)*(K z (b z x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (R j (b z (1:X)) x))) (e4385 (1:X) z y))) (e4391 x z))
theorem e4393 [Identities X] (x y z : X) : (s (x*y) (R (s z (b y z)) (b y (1:X)) (x*y))) = (((b y (1:X))*(x*y))*(K y (T x y))) :=
  (Eq.trans (e4392 (x*y) z y) (congrArg (fun j : X => (((b y (1:X))*(x*y))*(K y j))) (Eq.symm (e13 x y))))
theorem e4394 [Identities X] (x y z : X) : (s (x*y) (R (s z (b y z)) (b y (1:X)) (x*y))) = (((b y (1:X))*(x*y))*(K y x)) :=
  (Eq.trans (e4393 x y z) (congrArg (fun j : X => (((b y (1:X))*(x*y))*j)) (e2801 y x)))
theorem e4395 [Identities X] (x y : X) : (K (b (b x (1:X)) (1:X)) (b (b (b x (1:X)) (1:X)) (y*x))) = (K x y) :=
  (e4384 (y*x) (b x (1:X)) (K x y) (e4394 y x (1:X)))
theorem e4396 [Identities X] (x y z : X) : (b (x*(K y (b y z))) (x*(y*(s z y)))) = z :=
  (e117 (x*(K y (b y z))) z (x*(y*(s z y))) (e4197 x y z))
theorem e4397 [Identities X] (x y z : X) : (b (x*(K y (b y z))) (x*(y*(s z y)))) = (L z (K y (b y z)) x) :=
  (Eq.symm (Eq.trans (e30 z (K y (b y z)) x) (congrArg (fun j : X => (b (x*(K y (b y z))) (x*j))) (e4195 y z))))
theorem e4398 [Identities X] (x y z : X) : (L x (K y (b y x)) z) = x :=
  (Eq.symm (Eq.trans (Eq.symm (e4396 z y x)) (e4397 z y x)))
theorem e4399 [Identities X] (x y z : X) : (L (x*y) (K y x) z) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*y) j z)) (e4395 y x))) (e4398 (x*y) (b (b y (1:X)) (1:X)) z))
theorem e4400 [Identities X] (x y z : X) : (s (x*(y*z)) (L (z*y) (K y z) x)) = (x*(K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (L (z*y) (K y z) x))) (e2881 y z))) (e1576 x (K y z) (z*y)))
theorem e4401 [Identities X] (x y z : X) : (s (x*(y*z)) (z*y)) = (x*(K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(y*z)) j)) (e4399 z y x))) (e4400 x y z))
theorem e4402 [Identities X] (x y z : X) : ((x*y)*(T (z*(K y x)) (x*y))) = (z*(y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(T j (x*y)))) (e4401 z y x))) (e2313 (x*y) (z*(y*x))))
theorem e4403 [Identities X] (x y z : X) : ((x*(y*z))*(K z (L y z x))) = ((y*z)*(T (x*(K z y)) (y*z))) :=
  (Eq.trans (e2796 x y z) (Eq.symm (e4402 y z x)))
theorem e4404 [Identities X] (x y z : X) : (L (K x y) (T z (y*x)) (y*x)) = (K x (L y x z)) :=
  (e4315 z y x (K x (L y x z)) (e4403 z y x))
theorem e4405 [Identities X] (x y z : X) : (K x (L y x (s ((y*x)*z) (y*x)))) = (L (K x y) z (y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x y) j (y*x))) (e53 (y*x) z))) (e4404 x y (s ((y*x)*z) (y*x)))))
theorem e4406 [Identities X] (x y z : X) : (L (K x y) z (y*x)) = (K x y) :=
  (Eq.trans (Eq.symm (e4405 x y z)) (e3020 x y (s ((y*x)*z) (y*x))))
theorem e4407 [Identities X] (x y z : X) : (K x (R y x z)) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e4406 x y z)) (e4046 x y z)))
theorem e4408 [Identities X] (x y z u w : X) : (R (K x (T y z)) (x*u) w) = (K (R x u w) (T y (b x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (x*u) w)) (e3369 x y z))) (e3991 x (T y (b x z)) u w))
theorem e4409 [Identities X] (x y z u w : X) : (K (R x y z) (T u (b x w))) = (K (R x y z) (T u w)) :=
  (Eq.trans (Eq.symm (e4408 x u w y z)) (e3991 x (T u w) y z))
theorem e4410 [Identities X] (x y z u w : X) : (K (R (T x y) z u) (T w y)) = (K (R x z u) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (T w y))) (Eq.symm (e55 x y z u)))) (e2600 (R x z u) y w))
theorem e4411 [Identities X] (x y z u w : X) : (K (R (s x (s x y)) z u) w) = (K (R y z u) (T w (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R j z u) (T w (b y x)))) (e2245 x y))) (e4410 (s x (s x y)) (b y x) z u w)))
theorem e4412 [Identities X] (x y z u w : X) : (K (R (s x (s x y)) z u) w) = (K (R y z u) (T w x)) :=
  (Eq.trans (e4411 x y z u w) (e4409 y z u w x))
theorem e4413 [Identities X] (x y z u : X) : (K (R x (s y x) z) (T u y)) = (K (s (y*z) ((s y x)*z)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e49 y (s y x) z))) (e4412 y x (s y x) z u)))
theorem e4414 [Identities X] (x y z u : X) : (K (R x (s y x) z) u) = (K (s (y*z) ((s y x)*z)) (T u y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4413 x y z (T u y))) (e3181 (R x (s y x) z) u y)))
theorem e4415 [Identities X] (x y z u : X) : (x*(K (b y x) z)) = (u*x) → (K (s x y) z) = u :=
  fun h1 => (e18 (K (s x y) z) x u (Eq.trans (e2518 x y z) h1))
theorem e4416 [Identities X] (x y z : X) : (K (s x y) (T z x)) = (K (b y x) z) :=
  (e4415 x y (T z x) (K (b y x) z) (e2557 x (b y x) z))
theorem e4417 [Identities X] (x y z u : X) : (R (K (s x y) z) x u) = (K (s (x*u) (y*u)) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s (x*u) (j*u)) z)) (e97 x y))) (e3989 x u (s x y) z)))
theorem e4418 [Identities X] (x y z u : X) : (K (s (x*y) (z*y)) (T u x)) = (R (K (b z x) u) x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j x y)) (e4416 x z u))) (e4417 x z (T u x) y)))
theorem e4419 [Identities X] (x y z u : X) : (R (K (b (s x y) x) z) x u) = (K (R y (s x y) u) z) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e4414 y x u z))) (e4418 x u (s x y) z)))
theorem e4420 [Identities X] (x y z u : X) : (K (R x (s y x) z) u) = (R (K x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K j u) y z)) (e97 y x))) (e4419 y x u z)))
theorem e4421 [Identities X] (x y z u : X) : (R (K x y) (z*x) u) = (K (R x z u) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (R x j u) y)) (e15 z x))) (e4420 x (z*x) u y)))
theorem e4422 [Identities X] (x y z : X) : (K (R x y z) y) = (K x (R y x z)) :=
  (Eq.trans (Eq.symm (e4421 x y y z)) (e3472 x y x z))
theorem e4423 [Identities X] (x y z : X) : (K (R x y z) y) = (K x y) :=
  (Eq.trans (e4422 x y z) (e4407 x y z))
theorem e4424 [Identities X] (x y : X) : (K (b (s x y) (1:X)) x) = (K (b x y) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e2940 x y x))) (e4081 y x))
theorem e4425 [Identities X] (x y : X) : (s (x*(K (b y (1:X)) x)) ((b x (b y x))*x)) = y :=
  (e19 y ((b x (b y x))*x) (x*(K (b y (1:X)) x)) (e2365 y x))
theorem e4426 [Identities X] (x y : X) : (s (x*(K (b (s x y) (1:X)) x)) ((b x y)*x)) = (s x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(K (b (s x y) (1:X)) x)) ((b x j)*x))) (e97 x y))) (e4425 x (s x y)))
theorem e4427 [Identities X] (x y : X) : (s (x*(K (b x y) x)) ((b x y)*x)) = (s x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) ((b x y)*x))) (e4424 x y))) (e4426 x y))
theorem e4428 [Identities X] (x y : X) : (s (s x (s x y)) ((b y x)*y)) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j ((b y x)*y))) (Eq.symm (e2236 x y)))) (e4427 y x))
theorem e4429 [Identities X] (x y : X) : (b (s x y) (s y (s y x))) = ((b x y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s y (s y x)))) (e4428 y x))) (e97 (s y (s y x)) ((b x y)*x)))
theorem e4430 [Identities X] (x y z u : X) : (K x (s y (z*(K x u)))) = (K x (s y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e2474 z x u))) (e4021 x y (z*(K x u)) u)))
theorem e4431 [Identities X] (x y z u w : X) : (K x (s y ((z*(K u x))*w))) = (K x (s y (z*w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e3026 z u x w))) (e4430 x y ((z*(K u x))*w) (b ((s z u)*w) (z*w)))))
theorem e4432 [Identities X] (x y z u : X) : (K x (s y ((z*x)*u))) = (K x (s y ((x*z)*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y (j*u)))) (e6 x z))) (e4431 x y (x*z) z u))
theorem e4433 [Identities X] (x y z u : X) : (K x (s y ((x*z)*u))) = (K x (s y (x*(z*u)))) :=
  (Eq.trans (Eq.symm (e4432 x y z u)) (e4043 x y z u))
theorem e4434 [Identities X] (x y z u : X) : (s (b x (1:X)) (b x (K x (s y (x*(z*u)))))) = (K (s y ((x*z)*u)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b x (1:X)) (b x j))) (e4433 x y z u))) (e3099 x (s y ((x*z)*u))))
theorem e4435 [Identities X] (x y z u : X) : (K (s x ((y*z)*u)) y) = (K (s x (y*(z*u))) y) :=
  (Eq.trans (Eq.symm (e4434 y x z u)) (e3099 y (s x (y*(z*u)))))
theorem e4436 [Identities X] (x y : X) : (K (b x (s x (s (b y x) (T x y)))) x) = (s ((b y x)*(b (b y x) x)) (T x y)) :=
  (Eq.trans (e757 x (b y x) (T x y)) (congrArg (fun j : X => (s ((b y x)*j) (T x y))) (e1032 y x)))
theorem e4437 [Identities X] (x y : X) : (K (b x (s x (s (b y x) (T x y)))) x) = (s x (T x y)) :=
  (Eq.trans (e4436 x y) (congrArg (fun j : X => (s j (T x y))) (e3 (b y x) x)))
theorem e4438 [Identities X] (x y : X) : (K (b x (s x (s (b y x) (T x y)))) x) = (b (T x y) x) :=
  (Eq.trans (e4437 x y) (e1028 x y))
theorem e4439 [Identities X] (x y : X) : ((s (1:X) (T x y))*(K (b x (1:X)) x)) = (b (T x y) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (T x y))*j)) (e1120 x y))) (e45 (T x y)))
theorem e4440 [Identities X] (x y : X) : (x*((s (1:X) (T x y))*(K (b x (1:X)) x))) = (b (T x y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e4439 x y)))) (e375 x y))
theorem e4441 [Identities X] (x y : X) : ((x*(s (1:X) (T x y)))*(K (b x (1:X)) x)) = (b (T x y) x) :=
  (Eq.trans (e1207 x (s (1:X) (T x y))) (e4440 x y))
theorem e4442 [Identities X] (x y : X) : ((b x (1:X))*(x*(s (1:X) (T x y)))) = ((s (1:X) x)*(b (T x y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) x)*j)) (e4441 x y))) (e1820 x (x*(s (1:X) (T x y))))))
theorem e4443 [Identities X] (x y : X) : (T ((b x (1:X))*(x*y)) x) = ((b x (1:X))*(y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*(j*x))) (e9 x y))) (e2050 x (x*y))))
theorem e4444 [Identities X] (x y : X) : (((b x (1:X))*(x*y))*x) = (x*((b x (1:X))*(y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e4443 x y))) (e23 x ((b x (1:X))*(x*y)))))
theorem e4445 [Identities X] (x y : X) : (((b x (1:X))*(x*y))*x) = (L (y*x) (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e4444 x y))) (e246 x (y*x)))
theorem e4446 [Identities X] (x y : X) : (L ((s (1:X) (T x y))*x) (b x (1:X)) x) = (((s (1:X) x)*(b (T x y) x))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e4442 x y))) (e4445 x (s (1:X) (T x y)))))
theorem e4447 [Identities X] (x y : X) : (((s (1:X) x)*(b (T x y) x))*x) = (L (b (T x y) x) (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x (1:X)) x)) (e1027 x y))) (e4446 x y)))
theorem e4448 [Identities X] (x y : X) : (((s (1:X) x)*(K y x))*x) = (R (K y x) (b x (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b x (1:X)) x)) (e94 x y))) (e1080 ((s (1:X) x)*(K y x)) x)))
theorem e4449 [Identities X] (x y : X) : (R (K (b x (s x (s (b y x) (T x y)))) x) (b x (1:X)) x) = (((s (1:X) x)*(b (T x y) x))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((s (1:X) x)*j)*x)) (e4438 x y))) (e4448 x (b x (s x (s (b y x) (T x y)))))))
theorem e4450 [Identities X] (x y : X) : (R (K (b x (s x (s (b y x) (T x y)))) x) (b x (1:X)) x) = (L (b (T x y) x) (b x (1:X)) x) :=
  (Eq.trans (e4449 x y) (e4447 x y))
theorem e4451 [Identities X] (x y : X) : (R (b (T x y) x) (b x (1:X)) x) = (L (b (T x y) x) (b x (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (b x (1:X)) x)) (e4438 x y))) (e4450 x y))
theorem e4452 [Identities X] (x y : X) : (T (((s (1:X) x)*y)*x) (s (1:X) x)) = (R y (s (1:X) x) x) :=
  (Eq.symm (Eq.trans (e135 y (s (1:X) x) x) (congrArg (fun j : X => (T j (s (1:X) x))) (e51 (((s (1:X) x)*y)*x) x))))
theorem e4453 [Identities X] (x y : X) : (T (((s (1:X) x)*y)*x) (b x (1:X))) = (R y (s (1:X) x) x) :=
  (Eq.trans (Eq.symm (e3199 (((s (1:X) x)*y)*x) x)) (e4452 x y))

end AimBound.Cert
