import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq039

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is mbol_KK_to_aK1@1:6091. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e21834 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (a x x y) (b z (T u (b z (1:X))))) = (s u (z*(a x x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x x y) (b z j))) (e21829 u x y (b z (1:X))))) (e21833 x y z u))
theorem e21835 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s x (y*(a z z u))) = (b (a z z u) (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a z z u) j)) (e13863 y x))) (e21834 z u y x)))
theorem e21836 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s x ((a y y z)*u)) = (b (a y y z) (s x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e18732 y z u)))) (e21835 x u y z))
theorem e21837 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (s ((x*((a y y z)*u))*w) (u*w)) = (R (x*(a y y z)) u w) :=
  (Eq.symm (Eq.trans (e48 (x*(a y y z)) u w) (congrArg (fun j : X => (s (j*w) (u*w))) (e21687 x y z u))))
theorem e21838 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (R (x*(a y y z)) u (b x (s x ((a y y z)*u)))) = (s x (u*(b x (s x ((a y y z)*u))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (u*(b x (s x ((a y y z)*u)))))) (e21307 x ((a y y z)*u)))) (e21837 x y z u (b x (s x ((a y y z)*u))))))
theorem e21839 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (R (x*(a y y z)) u (b x (b (a y y z) (s x u)))) = (s x (u*(b x (s x ((a y y z)*u))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (x*(a y y z)) u (b x j))) (e21836 x y z u))) (e21838 x y z u))
theorem e21840 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (R (x*(a y y z)) u (b x (b (a y y z) (s x u)))) = (s x (u*(b x (b (a y y z) (s x u))))) :=
  (Eq.trans (e21839 x y z u) (congrArg (fun j : X => (s x (u*(b x j)))) (e21836 x y z u)))
theorem e21841 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (x*(a y y z)) u (b x (b (a y y z) (s x u)))) = (s x (u*(b x (b (a y y z) (s x u))))) :=
  (e12526 (L (x*(a y y z)) u (b x (b (a y y z) (s x u)))) (R (x*(a y y z)) u (b x (b (a y y z) (s x u)))) (s x (u*(b x (b (a y y z) (s x u))))) (e21369 (x*(a y y z)) u (b x (b (a y y z) (s x u)))) (e21840 x y z u))
theorem e21842 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s x (y*(b x (b (a z z u) (s x y))))) = (L (x*(a z z u)) y (b x (s x y))) :=
  (Eq.symm (e12526 (L (x*(a z z u)) y (b x (s x y))) (L (x*(a z z u)) y (b x (b (a z z u) (s x y)))) (s x (y*(b x (b (a z z u) (s x y))))) (Eq.symm (e21827 (x*(a z z u)) y x z u (s x y))) (e21841 x z u y)))
theorem e21843 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s x (y*(b x ((s x y)*(a z u u))))) = (L (x*(a u u z)) y (b x (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (y*(b x j)))) (e21805 u z (s x y)))) (e21842 x y u z))
theorem e21844 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s x (y*((b x (s x y))*(a z u u)))) = (L (x*(a u u z)) y (b x (s x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (y*j))) (e21826 x (s x y) z u))) (e21843 x y z u))
theorem e21845 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (a x y y) (s z (u*(b z (s z u))))) = (L (z*(a y y x)) u (b z (s z u))) :=
  (e21825 z u (b z (s z u)) x y (L (z*(a y y x)) u (b z (s z u))) (e21844 z u x y))
theorem e21846 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (x*(a y y z)) u (b x (s x u))) = (b (a z y y) (L x u (b u x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a z y y) j)) (e21331 x u))) (e21845 z y x u)))
theorem e21847 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (x*(a y y z)) u (b x (s x u))) = (L (b (a z y y) x) u (b u x)) :=
  (Eq.symm (e12439 (L (b (a z y y) x) u (b u x)) (b (a z y y) (L x u (b u x))) (L (x*(a y y z)) u (b x (s x u))) (e21816 z y x u (b u x)) (e21846 x y z u)))
theorem e21848 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (x*(a y y z)) u (b x (s x u))) = (L ((a y y z)*x) u (b u x)) :=
  (Eq.trans (e21847 x y z u) (congrArg (fun j : X => (L j u (b u x))) (e18161 z y x)))
theorem e21849 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x (L (b y (1:X)) z u))*(L y z u)) = ((L y z u)*x) :=
  (e21071 (T x (L (b y (1:X)) z u)) (T x (b (L y z u) (1:X))) ((L y z u)*x) (L y z u) (e16951 x y z u) (Eq.symm (e12481 x (L y z u))))
theorem e21850 [Identities X] (x y z u : X) : (R (b (L x y z) x) (L x y z) (b x u)) = (s u ((L x y z)*(b x u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (L x y z) (b x u))) (e5824 x y z))) (e1635 x (L x y z) u))
theorem e21851 [Identities X] [FlexibleAll X] (x y z u : X) : (s x ((L y z u)*(b y x))) = (b x ((s x (L y z u))*y)) :=
  (Eq.symm (e12439 (b x ((s x (L y z u))*y)) (b ((s x y)*(L y z u)) x) (s x ((L y z u)*(b y x))) (Eq.symm (e20964 x y (L y z u))) (e18035 x y z u)))
theorem e21852 [Identities X] [FlexibleAll X] (x y z u : X) : (R (b (L x y z) x) (L x y z) (b x u)) = (b u ((s u (L x y z))*x)) :=
  (e12526 (R (b (L x y z) x) (L x y z) (b x u)) (s u ((L x y z)*(b x u))) (b u ((s u (L x y z))*x)) (e21850 x y z u) (e21851 u x y z))
theorem e21853 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (b (L x y z) x) (L x y z) (b x u)) = (b u ((s u (L x y z))*x)) :=
  (e12526 (L (b (L x y z) x) (L x y z) (b x u)) (R (b (L x y z) x) (L x y z) (b x u)) (b u ((s u (L x y z))*x)) (e21369 (b (L x y z) x) (L x y z) (b x u)) (e21852 x y z u))
theorem e21854 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L (b (L x y z) x) (L x y z) (b x (z*(y*x)))) = (b (z*(y*x)) ((z*y)*x)) :=
  (Eq.trans (e21853 x y z (z*(y*x))) (congrArg (fun j : X => (b (z*(y*x)) (j*x))) (e1576 z y x)))
theorem e21855 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (b (L x y z) x) (L x y z) (b x (z*(y*x)))) = u → (a z y x) = u :=
  fun h1 => (e13324 z y x u (Eq.trans (Eq.symm (e21854 x y z)) h1))
theorem e21856 [Identities X] [FlexibleAll X] (x y z : X) : ((x*y)*(b (x*z) (x*y))) = ((s (x*y) z)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (x*y) z)*j)) (e9 x y))) (e21005 (x*y) z x)))
theorem e21857 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (L (b y z) y x)) = ((x*y)*(b (x*z) (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) j)) (Eq.symm (e209 y z x)))) (e12762 (x*y) (x*z)))
theorem e21858 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (L (b y z) y x)) = ((s (x*y) z)*y) :=
  (Eq.symm (e12439 ((s (x*y) z)*y) ((x*y)*(b (x*z) (x*y))) (s (x*y) (L (b y z) y x)) (Eq.symm (e21856 x y z)) (e21857 x y z)))
theorem e21859 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*y) z) = ((s (x*y) u)*y) → (L (b y u) y x) = z :=
  fun h1 => (e12518 (x*y) (L (b y u) y x) z (Eq.trans (e21858 x y u) (Eq.symm h1)))
theorem e21860 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L (b x (1:X)) (b y (1:X)) (b z (1:X))) = (b (L x y z) (1:X)) :=
  (Eq.symm (e12526 (b (L x y z) (1:X)) (R (b x (1:X)) (b y (1:X)) (b z (1:X))) (L (b x (1:X)) (b y (1:X)) (b z (1:X))) (Eq.symm (e13120 x y z)) (e21171 (b x (1:X)) (b y (1:X)) (b z (1:X)))))
theorem e21861 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x y)*(b z x)) = u → (x*(b (z*y) x)) = u :=
  fun h1 => (Eq.symm (e12469 (x*(b (z*y) x)) (b z x) u (Eq.trans (congrArg (fun j : X => (j*(b z x))) (e21060 x z y)) h1)))
theorem e21862 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x y)*(b x (s x z))) = u → (x*(b ((x*z)*y) x)) = u :=
  fun h1 => (e21861 x y (x*z) u (Eq.trans (congrArg (fun j : X => ((s x y)*j)) (e12760 x z)) h1))
theorem e21863 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b ((x*y)*(R (b x (s x y)) z u)) x)) = (s (s x y) (R (b x (s x y)) z u)) :=
  (e21862 x (R (b x (s x y)) z u) y (s (s x y) (R (b x (s x y)) z u)) (e21402 x (s x y) z u))
theorem e21864 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (x*(y*(R (b y (1:X)) z u))) x)) = (s (s x y) (R (b x (s x y)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b j x))) (e20143 x y z u))) (e21863 x y z u))
theorem e21865 [Identities X] [FlexibleAll X] (x y z : X) : (x*(b (x*y) x)) = z → (s x y) = z :=
  fun h1 => (Eq.symm (e12452 x (s x y) z (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e12760 x y))) h1)))
theorem e21866 [Identities X] [FlexibleAll X] (x y z u w : X) : (s (s x y) (R (b x (s x y)) z u)) = w → (s x (y*(R (b y (1:X)) z u))) = w :=
  fun h1 => (e21865 x (y*(R (b y (1:X)) z u)) w (Eq.trans (e21864 x y z u) h1))
theorem e21867 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R (s (s x y) x) z u) (s x y)) = (s x (y*(R (b y (1:X)) z u))) :=
  (Eq.symm (e21866 x y z u (b (R (s (s x y) x) z u) (s x y)) (e21400 (s x y) x z u)))
theorem e21868 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R (s x (x*y)) z u) (s x y)) = (s x (y*(R (b y (1:X)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j z u) (s x y))) (e12923 x y))) (e21867 x y z u))
theorem e21869 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (L (s x (x*y)) z u) (s x y)) = (s x (y*(R (b y (1:X)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (s x y))) (e21171 (s x (x*y)) z u))) (e21868 x y z u))
theorem e21870 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (L (s x (x*y)) z u) (s x y)) = (s x (y*(L (b y (1:X)) z u))) :=
  (Eq.trans (e21869 x y z u) (congrArg (fun j : X => (s x (y*j))) (e21171 (b y (1:X)) z u)))
theorem e21871 [Identities X] [FlexibleAll X] (x y : X) : (T (x*(s y x)) (b (b x (1:X)) y)) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b (b x (1:X)) y))) (e13233 y x))) (e12475 y (b x (1:X))))
theorem e21872 [Identities X] [FlexibleAll X] (x y : X) : (T (x*(s y x)) (x*y)) = y :=
  (Eq.symm (e12526 y (T (x*(s y x)) (b (b x (1:X)) y)) (T (x*(s y x)) (x*y)) (Eq.symm (e21871 x y)) (e14050 (x*(s y x)) x y)))
theorem e21873 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (x*(s y x)) z u) (x*y)) = (s (x*y) (L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) (L j z u))) (e21872 x y))) (e13188 (x*y) (x*(s y x)) z u)))
theorem e21874 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (x*(s y x)) z u) (x*y)) = ((s x (L y z u))*y) :=
  (Eq.symm (e12439 ((s x (L y z u))*y) (s (x*y) (L y z u)) (b (L (x*(s y x)) z u) (x*y)) (Eq.symm (e5365 x y z u)) (e21873 x y z u)))
theorem e21875 [Identities X] [FlexibleAll X] (x y z u : X) : ((s x (b (R (s y x) z u) y))*y) = (x*(R (b x y) z u)) :=
  (e21071 (s x (b (R (s y x) z u) y)) ((s x y)*(R (b (s x y) (1:X)) z u)) (x*(R (b x y) z u)) y (Eq.symm (e21410 x y z u)) (Eq.symm (e1509 x y z u)))
theorem e21876 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((s x (b (L (s y x) z u) y))*y) = (x*(R (b x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x (b j y))*y)) (e21171 (s y x) z u))) (e21875 x y z u))
theorem e21877 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((s x (b (L (s y x) z u) y))*y) = (x*(L (b x y) z u)) :=
  (Eq.trans (e21876 x y z u) (congrArg (fun j : X => (x*j)) (e21171 (b x y) z u)))
theorem e21878 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s (x*(L (b x y) z u)) y) = (s x (b (L (s y x) z u) y)) :=
  (e19 (s x (b (L (s y x) z u) y)) y (x*(L (b x y) z u)) (e21877 x y z u))
theorem e21879 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((s x y)*(L (b (s x y) (1:X)) z u)) = (s x (b (L (s y x) z u) y)) :=
  (e12526 ((s x y)*(L (b (s x y) (1:X)) z u)) (s (x*(L (b x y) z u)) y) (s x (b (L (s y x) z u) y)) (e1426 x y z u) (e21878 x y z u))
theorem e21880 [Identities X] [FlexibleAll X] (x y : X) : (b (s x (x*y)) (s x y)) = x :=
  (e12519 (s x y) x (s x (x*y)) (e12923 x y))
theorem e21881 [Identities X] [FlexibleAll X] (x y z u : X) : (L (R (b x (1:X)) y z) x (b x u)) = (R (L (b x (1:X)) x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e12720 x u))) (e168 (b x (1:X)) x (b x u) y z)))
theorem e21882 [Identities X] [FlexibleAll X] (x y z u : X) : (L (R (b x (1:X)) y z) x (b x u)) = (L (R (b x (1:X)) y z) x u) :=
  (Eq.symm (e12439 (L (R (b x (1:X)) y z) x u) (R (L (b x (1:X)) x u) y z) (L (R (b x (1:X)) y z) x (b x u)) (Eq.symm (e168 (b x (1:X)) x u y z)) (e21881 x y z u)))
theorem e21883 [Identities X] [FlexibleAll X] (x y z : X) : ((R (b x (1:X)) y z)*x) = (x*(R (b x (1:X)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(R j y z))) (e15652 x))) (e56 x (b x (1:X)) y z)))
theorem e21884 [Identities X] [FlexibleAll X] (x y z u : X) : ((R (R (b x (1:X)) x y) z u)*(x*y)) = ((x*(R (b x (1:X)) z u))*y) :=
  (Eq.trans (e921 (b x (1:X)) x y z u) (congrArg (fun j : X => (j*y)) (e21883 x z u)))
theorem e21885 [Identities X] [FlexibleAll X] (x y z u : X) : ((R (L (b x (1:X)) x y) z u)*(x*y)) = ((x*(R (b x (1:X)) z u))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R j z u)*(x*y))) (e17439 x y))) (e21884 x y z u))
theorem e21886 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (R (b x (1:X)) y z) x u)*(x*u)) = ((x*(R (b x (1:X)) y z))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*u))) (e168 (b x (1:X)) x u y z))) (e21885 x u y z))
theorem e21887 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (R (b x (1:X)) y z) x (b x u))*u) = ((x*(R (b x (1:X)) y z))*(b x u)) :=
  (e12527 (L (R (b x (1:X)) y z) x (b x u)) x u ((x*(R (b x (1:X)) y z))*(b x u)) (e21886 x y z (b x u)))
theorem e21888 [Identities X] [FlexibleAll X] (x y z u : X) : ((L (R (b x (1:X)) y z) x u)*u) = ((x*(R (b x (1:X)) y z))*(b x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e21882 x y z u))) (e21887 x y z u))
theorem e21889 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (R x (a y z z) u) = x :=
  (e21752 x (a y z z) u x (e21685 x y z u))
theorem e21890 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (R x (a y z z) u) = w → w = x :=
  fun h1 => (e12658 w (a y z z) u x (Eq.trans (e21889 w y z u) (Eq.symm h1)))
theorem e21891 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (a x y y) z u) = (a x y y) :=
  (e265 u z (a x y y) (e21678 u z x y))
theorem e21892 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s (x*y) (a z u u)) = (x*(s y (a z u u))) :=
  (e21049 (a z u u) (L (a z u u) (s y (a z u u)) x) (x*(s y (a z u u))) (x*y) (Eq.symm (e21891 z u (s y (a z u u)) x)) (Eq.symm (e2482 (a z u u) y x)))
theorem e21893 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (a x y y) (z*u)) = (z*(s u (a x y y))) :=
  (e19218 (z*u) x y (z*(s u (a x y y))) (e21892 z u x y))
theorem e21894 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (a x y y) (z*u)) = (z*(b (a x y y) u)) :=
  (Eq.trans (e21893 x y z u) (congrArg (fun j : X => (z*j)) (e20141 u x y)))
theorem e21895 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (x*((a y z z)*(b x u))) = ((a y z z)*u) :=
  (Eq.symm (e21300 (a y z z) (x*((a y z z)*(b x u))) x (a y z z) u (e21894 y z x ((a y z z)*(b x u)))))
theorem e21896 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((a x y y)*(b z (b (a x y y) u))) = (b z u) :=
  (Eq.symm (e12977 u ((a x y y)*(b (a x y y) u)) z ((a x y y)*(b z (b (a x y y) u))) (Eq.symm (e3 (a x y y) u)) (e21895 z x y (b (a x y y) u))))
theorem e21897 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((x*(a y z z))*u) = (x*((a y z z)*u)) :=
  (e21070 u (L u (a y z z) x) (x*(a y z z)) (x*((a y z z)*u)) (Eq.symm (e21685 u y z x)) (Eq.symm (e30 u (a y z z) x)))
theorem e21898 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b ((a x y y)*z) u) = (b z (b (a x y y) u)) :=
  (e12526 (b ((a x y y)*z) u) (L (b z (b (a x y y) u)) z (a x y y)) (b z (b (a x y y) u)) (Eq.symm (e212 z (a x y y) u)) (e21665 (b z (b (a x y y) u)) z x y))
theorem e21899 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (x*(a y z z)) u) = (b x (b (a y z z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e17799 y z x))) (e21898 y z x u))
theorem e21900 [Identities X] [FlexibleAll X] (x y : X) : ((a x y y)*(L y y x)) = y :=
  (e21071 (a x y y) (b (L y y x) y) y (L y y x) (Eq.symm (e17855 y x)) (e5824 y y x))
theorem e21901 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (L ((a x y y)*y) y x) = y :=
  (Eq.symm (e12439 y ((a x y y)*(L y y x)) (L ((a x y y)*y) y x) (Eq.symm (e21900 x y)) (e21814 x y y y x)))
theorem e21902 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (L (x*(a y x x)) x y) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x y)) (e17794 y x x))) (e21901 y x))
theorem e21903 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L ((x*(a y x x))*(L (b (x*(a y x x)) (1:X)) z u)) x y) = (x*(L (b (L (x*(a y x x)) x y) (1:X)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (L (x*(a y x x)) x y) (1:X)) z u))) (e21902 x y))) (e226 (x*(a y x x)) x y z u)))
theorem e21904 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L ((x*(a y x x))*(L (b (x*(a y x x)) (1:X)) z u)) x y) = (x*(L (b x (1:X)) z u)) :=
  (Eq.trans (e21903 x y z u) (congrArg (fun j : X => (x*(L (b j (1:X)) z u))) (e21902 x y)))
theorem e21905 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L ((x*(a y x x))*(L (b x (b (a y x x) (1:X))) z u)) x y) = (x*(L (b x (1:X)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L ((x*(a y x x))*(L j z u)) x y)) (e21899 x y x (1:X)))) (e21904 x y z u))
theorem e21906 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (x*((a y x x)*(L (b x (b (a y x x) (1:X))) z u))) x y) = (x*(L (b x (1:X)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j x y)) (e21897 x y x (L (b x (b (a y x x) (1:X))) z u)))) (e21905 x y z u))
theorem e21907 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (x*(L ((a y x x)*(b x (b (a y x x) (1:X)))) z u)) x y) = (x*(L (b x (1:X)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) x y)) (Eq.symm (e21814 y x (b x (b (a y x x) (1:X))) z u)))) (e21906 x y z u))
theorem e21908 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (x*(L (b x (1:X)) y z)) x u) = (x*(L (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*(L j y z)) x u)) (e21896 u x x (1:X)))) (e21907 x u y z))
theorem e21909 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((x*y)*(y*(L (b y (1:X)) z u))) = (x*(y*(y*(L (b y (1:X)) z u)))) :=
  (e21070 (y*(L (b y (1:X)) z u)) (L (y*(L (b y (1:X)) z u)) y x) (x*y) (x*(y*(y*(L (b y (1:X)) z u)))) (Eq.symm (e21908 y z u x)) (Eq.symm (e30 (y*(L (b y (1:X)) z u)) y x)))
theorem e21910 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((x*(y*(L (b y (1:X)) z u)))*y) = (x*(y*(y*(L (b y (1:X)) z u)))) :=
  (e12526 ((x*(y*(L (b y (1:X)) z u)))*y) ((x*y)*(y*(L (b y (1:X)) z u))) (x*(y*(y*(L (b y (1:X)) z u)))) (e616 x y z u) (e21909 x y z u))
theorem e21911 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*(y*(x*(L (b x (1:X)) z u)))) (y*(x*(L (b x (1:X)) z u)))) = (R x y (L (x*(L (b x (1:X)) z u)) y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(y*(x*(L (b x (1:X)) z u)))) (y*j))) (e12863 x z u y))) (e5051 x y (x*(L (b x (1:X)) z u))))
theorem e21912 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y (L (x*(L (b x (1:X)) z u)) y x)) = x :=
  (Eq.symm (e12594 x (y*(x*(L (b x (1:X)) z u))) (R x y (L (x*(L (b x (1:X)) z u)) y x)) (e21911 x y z u)))
theorem e21913 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y (x*(L (b x (1:X)) z u))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (e12863 x z u y))) (e21912 x y z u))
theorem e21914 [Identities X] [FlexibleAll X] (x y z u w : X) : (R x y (x*(L (b x (1:X)) z u))) = (b w (w*x)) :=
  (Eq.symm (e12439 (b w (w*x)) x (R x y (x*(L (b x (1:X)) z u))) (e9 w x) (e21913 x y z u)))
theorem e21915 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 v6 : X) : (R x y (x*(L (b x (1:X)) z u))) = (b (w*(x*(L (b x (1:X)) v5 v6))) (w*(x*(x*(L (b x (1:X)) v5 v6))))) :=
  (Eq.trans (e21914 x y z u (w*(x*(L (b x (1:X)) v5 v6)))) (congrArg (fun j : X => (b (w*(x*(L (b x (1:X)) v5 v6))) j)) (e21910 w x v5 v6)))
theorem e21916 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 v6 : X) : (R x y (x*(L (b x (1:X)) z u))) = (L (T x (x*(L (b x (1:X)) w v5))) (x*(L (b x (1:X)) w v5)) v6) :=
  (Eq.symm (e12439 (L (T x (x*(L (b x (1:X)) w v5))) (x*(L (b x (1:X)) w v5)) v6) (b (v6*(x*(L (b x (1:X)) w v5))) (v6*(x*(x*(L (b x (1:X)) w v5))))) (R x y (x*(L (b x (1:X)) z u))) (Eq.symm (e151 v6 (x*(L (b x (1:X)) w v5)) x)) (e21915 x y z u v6 w v5)))
theorem e21917 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 v6 : X) : (R x y (x*(L (b x (1:X)) z u))) = (L x (x*(L (b x (1:X)) w v5)) v6) :=
  (Eq.trans (e21916 x y z u w v5 v6) (congrArg (fun j : X => (L j (x*(L (b x (1:X)) w v5)) v6)) (e194 x w v5)))
theorem e21918 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L x (x*(L (b x (1:X)) y z)) u) = x :=
  (e21890 x (1:X) (1:X) (x*(L (b x (1:X)) (1:X) (1:X))) (L x (x*(L (b x (1:X)) y z)) u) (e21917 x (a (1:X) (1:X) (1:X)) (1:X) (1:X) y z u))
theorem e21919 [FlexibleAll X] (x y : X) : (b (b x (1:X)) (1:X)) = y → y = x :=
  fun h1 => (e12497 (1:X) x y (Eq.trans (congrArg (fun j : X => (b j (1:X))) (e12528 x)) h1))
theorem e21920 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (b y (1:X))) (1:X)) = z → (s y (b x (1:X))) = z :=
  fun h1 => (Eq.symm (e21919 (s y (b x (1:X))) z (Eq.trans (congrArg (fun j : X => (b j (1:X))) (e13113 y x)) h1)))
theorem e21921 [FlexibleAll X] (x y z : X) : ((b (b x (1:X)) (1:X))*y) = z → (x*y) = z :=
  fun h1 => (e21022 (1:X) x y z (Eq.trans (congrArg (fun j : X => (j*y)) (e12528 (b x (1:X)))) h1))
theorem e21922 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (R x y z) x) (1:X)) = ((b x (1:X))*(R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e12823 x y z))) (e13108 (R x y z) x))
theorem e21923 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (R (b x (1:X)) y z) (b x (1:X))) (1:X)) = (x*(R (b x (1:X)) y z)) :=
  (Eq.symm (e21921 x (R (b x (1:X)) y z) (b (b (R (b x (1:X)) y z) (b x (1:X))) (1:X)) (Eq.symm (e21922 (b x (1:X)) y z))))
theorem e21924 [Identities X] [FlexibleAll X] (x y z : X) : (s x (b (R (b x (1:X)) y z) (1:X))) = (x*(R (b x (1:X)) y z)) :=
  (e21920 (R (b x (1:X)) y z) x (x*(R (b x (1:X)) y z)) (e21923 x y z))
theorem e21925 [Identities X] [FlexibleAll X] (x y z : X) : (s x (L x (b y (1:X)) (b z (1:X)))) = (x*(R (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e13123 x y z)))) (e21924 x y z))
theorem e21926 [Identities X] [FlexibleAll X] (x y z : X) : (s x (x*(R (b x (1:X)) y z))) = (L x (b y (1:X)) (b z (1:X))) :=
  (e21049 (x*(R (b x (1:X)) y z)) (s x (L x (b y (1:X)) (b z (1:X)))) (L x (b y (1:X)) (b z (1:X))) x (Eq.symm (e21925 x y z)) (Eq.symm (e5824 x (b y (1:X)) (b z (1:X)))))
theorem e21927 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R (s x (x*(R (b x (1:X)) y z))) (x*(R (b x (1:X)) y z)) (b x u)) u) = ((L (R (b x (1:X)) y z) x u)*u) :=
  (e12439 (b (R (s x (x*(R (b x (1:X)) y z))) (x*(R (b x (1:X)) y z)) (b x u)) u) ((x*(R (b x (1:X)) y z))*(b x u)) ((L (R (b x (1:X)) y z) x u)*u) (e1773 x (x*(R (b x (1:X)) y z)) u) (e21888 x y z u))
theorem e21928 [Identities X] [FlexibleAll X] (x y z u : X) : (b (R (L x (b y (1:X)) (b z (1:X))) (x*(R (b x (1:X)) y z)) (b x u)) u) = ((L (R (b x (1:X)) y z) x u)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R j (x*(R (b x (1:X)) y z)) (b x u)) u)) (e21926 x y z))) (e21927 x y z u))
theorem e21929 [Identities X] [FlexibleAll X] (x y z u : X) : (b (L (R x (x*(R (b x (1:X)) y z)) (b x u)) (b y (1:X)) (b z (1:X))) u) = ((L (R (b x (1:X)) y z) x u)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e168 x (b y (1:X)) (b z (1:X)) (x*(R (b x (1:X)) y z)) (b x u)))) (e21928 x y z u))
theorem e21930 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (L (R x (x*(L (b x (1:X)) y z)) (b x u)) (b y (1:X)) (b z (1:X))) u) = ((L (R (b x (1:X)) y z) x u)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L (R x (x*j) (b x u)) (b y (1:X)) (b z (1:X))) u)) (e21171 (b x (1:X)) y z))) (e21929 x y z u))
theorem e21931 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (L (L x (x*(L (b x (1:X)) y z)) (b x u)) (b y (1:X)) (b z (1:X))) u) = ((L (R (b x (1:X)) y z) x u)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j (b y (1:X)) (b z (1:X))) u)) (e21171 x (x*(L (b x (1:X)) y z)) (b x u)))) (e21930 x y z u))
theorem e21932 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((L (R (b x (1:X)) y z) x u)*u) = (b (L x (b y (1:X)) (b z (1:X))) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j (b y (1:X)) (b z (1:X))) u)) (e21918 x y z (b x u)))) (e21931 x y z u)))
theorem e21933 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((x*(R (b x (1:X)) y z))*(b x u)) = (b (L x (b y (1:X)) (b z (1:X))) u) :=
  (e12526 ((x*(R (b x (1:X)) y z))*(b x u)) ((L (R (b x (1:X)) y z) x u)*u) (b (L x (b y (1:X)) (b z (1:X))) u) (Eq.symm (e21888 x y z u)) (e21932 x y z u))
theorem e21934 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((x*(L (b x (1:X)) y z))*(b x u)) = (b (L x (b y (1:X)) (b z (1:X))) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(b x u))) (e21171 (b x (1:X)) y z))) (e21933 x y z u))
theorem e21935 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (((s x (x*y))*(L (b (s x (x*y)) (1:X)) z u))*x) = (b (L (s x (x*y)) (b z (1:X)) (b u (1:X))) (s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((s x (x*y))*(L (b (s x (x*y)) (1:X)) z u))*j)) (e21880 x y))) (e21934 (s x (x*y)) z u (s x y)))
theorem e21936 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (L (s x (x*y)) (b z (1:X)) (b u (1:X))) (s x y)) = ((s x (b (L (s (x*y) x) z u) (x*y)))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (e21879 x (x*y) z u))) (e21935 x y z u)))
theorem e21937 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (L (s x (x*y)) (b z (1:X)) (b u (1:X))) (s x y)) = ((s x (b (L (x*(s y x)) z u) (x*y)))*x) :=
  (Eq.trans (e21936 x y z u) (congrArg (fun j : X => ((s x (b (L j z u) (x*y)))*x)) (e13232 x y)))
theorem e21938 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (L (s x (x*y)) (b z (1:X)) (b u (1:X))) (s x y)) = ((s x ((s x (L y z u))*y))*x) :=
  (Eq.trans (e21937 x y z u) (congrArg (fun j : X => ((s x j)*x)) (e21874 x y z u)))
theorem e21939 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (L (s x (x*y)) (b z (1:X)) (b u (1:X))) (s x y)) = (x*(b ((s x (L y z u))*y) x)) :=
  (Eq.symm (e12439 (x*(b ((s x (L y z u))*y) x)) ((s x ((s x (L y z u))*y))*x) (b (L (s x (x*y)) (b z (1:X)) (b u (1:X))) (s x y)) (Eq.symm (e21366 x ((s x (L y z u))*y))) (e21938 x y z u)))
theorem e21940 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (L (s x (x*y)) (b z (1:X)) (b u (1:X))) (s x y)) = ((s x y)*(L y z u)) :=
  (Eq.symm (e12439 ((s x y)*(L y z u)) (x*(b ((s x (L y z u))*y) x)) (b (L (s x (x*y)) (b z (1:X)) (b u (1:X))) (s x y)) (Eq.symm (e21059 x (L y z u) y)) (e21939 x y z u)))
theorem e21941 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s x (y*(L (b y (1:X)) (b z (1:X)) (b u (1:X))))) = ((s x y)*(L y z u)) :=
  (e12526 (s x (y*(L (b y (1:X)) (b z (1:X)) (b u (1:X))))) (b (L (s x (x*y)) (b z (1:X)) (b u (1:X))) (s x y)) ((s x y)*(L y z u)) (Eq.symm (e21870 x y (b z (1:X)) (b u (1:X)))) (e21940 x y z u))
theorem e21942 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s x (y*(b (L y z u) (1:X)))) = ((s x y)*(L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (y*j))) (e21860 y z u))) (e21941 x y z u))
theorem e21943 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s x (b (L y z u) y)) = ((s x y)*(L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e3420 y z u))) (e21942 x y z u))
theorem e21944 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (b (L x y z) x) (L x y z) u) = (b (L x y z) x) :=
  (e21859 u (L x y z) (b (L x y z) x) x (e21943 (u*(L x y z)) x y z))
theorem e21945 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y z) = (b (L z y x) z) :=
  (e21855 z y x (b (L z y x) z) (e21944 z y x (b z (x*(y*z)))))
theorem e21946 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((s x y)*(L y z u)) = (s x (a u z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (Eq.symm (e21945 u z y)))) (e21943 x y z u)))
theorem e21947 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s (x*y) (a z u y)) = (x*(L y u z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L y u z))) (e15 x y))) (e21946 (x*y) y u z)))
theorem e21948 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (((L x y z)*u)*(a z y x)) = ((T u (L (b x (1:X)) y z))*x) :=
  (e21071 ((L x y z)*u) ((T u (L (b x (1:X)) y z))*(L x y z)) ((T u (L (b x (1:X)) y z))*x) (a z y x) (Eq.symm (e21849 u x y z)) (e21947 (T u (L (b x (1:X)) y z)) x z y))
theorem e21949 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (((L x y z)*u)*(a z y x)) = (L (x*u) z (K y x)) :=
  (e12526 (((L x y z)*u)*(a z y x)) ((T u (L (b x (1:X)) y z))*x) (L (x*u) z (K y x)) (e21948 x y z u) (e19057 u x y z))
theorem e21950 [Identities X] (x y : X) : ((x*(s (1:X) y))*y) = (R x (b y (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e1078 x y))) (e17 (R x (b y (1:X)) y) y))
theorem e21951 [Identities X] (x y : X) : (b x (R x (b y (1:X)) y)) = (a x (s (1:X) y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e21950 x y))) (e1413 x y))
theorem e21952 [Identities X] (x y : X) : (a x (s (1:X) y) y) = (a x (b y (1:X)) y) :=
  (e12526 (a x (s (1:X) y) y) (b x (R x (b y (1:X)) y)) (a x (b y (1:X)) y) (Eq.symm (e21951 x y)) (e4810 x y))
theorem e21953 [FlexibleAll X] (x y : X) : (b x ((x*(b y (1:X)))*y)) = (a x (s (1:X) y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((x*j)*y))) (e12528 y))) (e1413 x y))
theorem e21954 [Identities X] [FlexibleAll X] (x y : X) : (b x (L x (b y (1:X)) y)) = (a x (s (1:X) y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e16718 x y))) (e21953 x y))
theorem e21955 [Identities X] [FlexibleAll X] (x y : X) : (b x (L x (b y (1:X)) y)) = (a x (b y (1:X)) y) :=
  (Eq.symm (e12439 (a x (b y (1:X)) y) (a x (s (1:X) y) y) (b x (L x (b y (1:X)) y)) (Eq.symm (e21952 x y)) (e21954 x y)))
theorem e21956 [Identities X] [FlexibleAll X] (x y : X) : (b x (L x y (b y (1:X)))) = (a x (b y (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e16716 x y))) (e21955 x y))
theorem e21957 [Identities X] [FlexibleAll X] (x y : X) : (a x (b y (1:X)) y) = (a x y (b y (1:X))) :=
  (Eq.symm (e17021 x y (a x (b y (1:X)) y) (e21956 x y)))
theorem e21958 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b x ((s x (L y z u))*y)) = (b (L y z u) y) :=
  (e12526 (b x ((s x (L y z u))*y)) (L (b (L y z u) y) (L y z u) (b y x)) (b (L y z u) y) (Eq.symm (e21853 y z u x)) (e21944 y z u (b y x)))
theorem e21959 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s x ((L y z u)*(b y x))) = (b (L y z u) y) :=
  (e12526 (s x ((L y z u)*(b y x))) (b x ((s x (L y z u))*y)) (b (L y z u) y) (e21851 x y z u) (e21958 x y z u))
theorem e21960 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (b (L x y z) x) u) = ((L x y z)*(b x u)) :=
  (e12519 u ((L x y z)*(b x u)) (b (L x y z) x) (e21959 u x y z))
theorem e21961 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((L x y z)*(b x u)) = (b (a z y x) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (Eq.symm (e21945 z y x)))) (e21960 x y z u)))
theorem e21962 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (x*(b (a y z x) u)) = ((L x z y)*u) :=
  (e21070 (b (a y z x) u) ((L x z y)*(b x u)) x ((L x z y)*u) (Eq.symm (e21961 x z y u)) (e7468 x z y u))
theorem e21963 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (a x y z) u) = ((a z y x)*u) :=
  (Eq.symm (e12425 z ((a z y x)*u) ((L z y x)*u) (b (a x y z) u) (e21795 z y x u) (e21962 z x y u)))
theorem e21964 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b x (s x (a y z u))) = (a u z y) :=
  (e21643 (a u z y) x (a y z u) (e21963 u z y x))
theorem e21965 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (s x (a y (b y (1:X)) z)) = (x*(a z y (b y (1:X)))) :=
  (Eq.symm (e21070 (a z y (b y (1:X))) (a z (b y (1:X)) y) x (s x (a y (b y (1:X)) z)) (Eq.symm (e21957 z y)) (e21964 x y (b y (1:X)) z)))
theorem e21966 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (T x z)) = x :=
  (e12463 (L x y (T x z)) z (L (T x z) y (T x z)) x (Eq.symm (e41 x z y (T x z))) (Eq.symm (e12457 (T x z) y)))
theorem e21967 [Identities X] [FlexibleAll X] (x y z : X) : (s ((T x y)*z) x) = ((T x y)*(s z x)) :=
  (e21049 x (L x (s z x) (T x y)) ((T x y)*(s z x)) ((T x y)*z) (Eq.symm (e21966 x (s z x) y)) (Eq.symm (e2482 x z (T x y))))
theorem e21968 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (1:X)) x ((T x y)*(s z x))) = (b ((T x y)*z) (s ((T x y)*z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (1:X)) x j)) (e21967 x y z))) (e110 x ((T x y)*z)))
theorem e21969 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x (1:X)) x ((T x y)*(s z x))) = (b ((T x y)*z) ((T x y)*(s z x))) :=
  (Eq.trans (e21968 x y z) (congrArg (fun j : X => (b ((T x y)*z) j)) (e21967 x y z)))
theorem e21970 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (b y ((T y z)*u))) = (L x y ((T y z)*(s u y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e21967 y z u))) (e12552 x y ((T y z)*u))))
theorem e21971 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L x y ((T y z)*(s u y))) = (L x y (u*(K y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e21114 y z u))) (e21970 x y z u)))
theorem e21972 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (b ((T x y)*z) ((T x y)*(s z x))) = (L (b x (1:X)) x (z*(K x y))) :=
  (e12526 (b ((T x y)*z) ((T x y)*(s z x))) (L (b x (1:X)) x ((T x y)*(s z x))) (L (b x (1:X)) x (z*(K x y))) (Eq.symm (e21969 x y z)) (e21971 (b x (1:X)) x y z))
theorem e21973 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (b ((T x y)*z) ((T x y)*(s z x))) = (L (b x (1:X)) x z) :=
  (Eq.symm (e12439 (L (b x (1:X)) x z) (L (b x (1:X)) x (z*(K x y))) (b ((T x y)*z) ((T x y)*(s z x))) (Eq.symm (e4145 x z y)) (e21972 x y z)))
theorem e21974 [Identities X] [FlexibleAll X] (x y z : X) : ((T (x*y) (b (s z x) z))*(b z (s z x))) = (x*((b z (s z x))*y)) :=
  (Eq.symm (e12439 (x*((b z (s z x))*y)) ((b z (s z x))*(x*y)) ((T (x*y) (b (s z x) z))*(b z (s z x))) (Eq.symm (e18692 z x y)) (e12841 (x*y) (s z x) z)))
theorem e21975 [Identities X] [FlexibleAll X] (x y z : X) : ((T (x*y) x)*(b z (s z x))) = (x*((b z (s z x))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (x*y) j)*(b z (s z x)))) (e97 z x))) (e21974 x y z))
theorem e21976 [Identities X] [FlexibleAll X] (x y z : X) : ((x*y)*(b z (s z y))) = (y*((b z (s z y))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b z (s z y)))) (e12464 y x))) (e21975 y x z))
theorem e21977 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(b ((T y z)*u) ((T y z)*(s u y)))) = (y*((b ((T y z)*u) (s ((T y z)*u) y))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(b ((T y z)*u) j))) (e21967 y z u))) (e21976 x y ((T y z)*u)))
theorem e21978 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (x*((b ((T x y)*z) (s ((T x y)*z) x))*u)) = ((u*x)*(L (b x (1:X)) x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((u*x)*j)) (e21973 x y z))) (e21977 u x y z)))
theorem e21979 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (x*((b ((T x y)*z) ((T x y)*(s z x)))*u)) = ((u*x)*(L (b x (1:X)) x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((b ((T x y)*z) j)*u))) (e21967 x y z))) (e21978 x y z u))
theorem e21980 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((x*y)*(L (b y (1:X)) y z)) = (y*((L (b y (1:X)) y z)*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(j*x))) (e21973 y (1:X) z))) (e21979 y (1:X) z x)))
theorem e21981 [Identities X] [FlexibleAll X] (x y : X) : (T (b (x*y) x) y) = (L (b y (1:X)) y x) :=
  (Eq.trans (e250 x y y) (congrArg (fun j : X => (L j y x)) (e15652 y)))
theorem e21982 [Identities X] [FlexibleAll X] (x y : X) : (T (b x (s x y)) y) = (L (b y (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e12760 x y))) (e21981 x y))
theorem e21983 [Identities X] [FlexibleAll X] (x y z : X) : (R x y (L (b y (1:X)) y z)) = (R x y (b z (s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (e21982 z y))) (e4283 x y (b z (s z y))))
theorem e21984 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (R x y (L (b y (1:X)) y z)) = (L x y (b z (s z y))) :=
  (e12526 (R x y (L (b y (1:X)) y z)) (R x y (b z (s z y))) (L x y (b z (s z y))) (e21983 x y z) (e21171 x y (b z (s z y))))
theorem e21985 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (s ((x*y)*(L (b y (1:X)) y z)) (y*(L (b y (1:X)) y z))) = (L x y (b z (s z y))) :=
  (e12526 (s ((x*y)*(L (b y (1:X)) y z)) (y*(L (b y (1:X)) y z))) (R x y (L (b y (1:X)) y z)) (L x y (b z (s z y))) (Eq.symm (e48 x y (L (b y (1:X)) y z))) (e21984 x y z))
theorem e21986 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (s (x*((L (b x (1:X)) x y)*z)) (x*(L (b x (1:X)) x y))) = (L z x (b y (s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*(L (b x (1:X)) x y)))) (e21980 z x y))) (e21985 z x y))
theorem e21987 [Identities X] [FlexibleAll X] (x y z u : X) : (s (x*y) (x*(L (b x (1:X)) z u))) = (x*(s y (x*(L (b x (1:X)) z u)))) :=
  (e21049 (x*(L (b x (1:X)) z u)) (L (x*(L (b x (1:X)) z u)) (s y (x*(L (b x (1:X)) z u))) x) (x*(s y (x*(L (b x (1:X)) z u)))) (x*y) (Eq.symm (e12863 x z u (s y (x*(L (b x (1:X)) z u))))) (Eq.symm (e2482 (x*(L (b x (1:X)) z u)) y x)))
theorem e21988 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (x*(s ((L (b x (1:X)) x y)*z) (x*(L (b x (1:X)) x y)))) = (L z x (b y (s y x))) :=
  (Eq.symm (e12526 (L z x (b y (s y x))) (s (x*((L (b x (1:X)) x y)*z)) (x*(L (b x (1:X)) x y))) (x*(s ((L (b x (1:X)) x y)*z) (x*(L (b x (1:X)) x y)))) (Eq.symm (e21986 x y z)) (e21987 x ((L (b x (1:X)) x y)*z) x y)))
theorem e21989 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (x*(s ((L (b x (1:X)) x y)*z) (a x (b x (1:X)) y))) = (L z x (b y (s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(s ((L (b x (1:X)) x y)*z) j))) (e12906 x y))) (e21988 x y z))
theorem e21990 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (x*(((L (b x (1:X)) x y)*z)*(a y x (b x (1:X))))) = (L z x (b y (s y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e21965 ((L (b x (1:X)) x y)*z) x y))) (e21989 x y z))
theorem e21991 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L x y (b z (s z y))) = (y*(L ((b y (1:X))*x) z (K y (b y (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e21949 (b y (1:X)) y z x))) (e21990 y z x)))
theorem e21992 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L x y (b z (s z y))) = (y*((b y (1:X))*x)) :=
  (Eq.trans (e21991 x y z) (congrArg (fun j : X => (y*j)) (e1571 ((b y (1:X))*x) z y)))
theorem e21993 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L x y (b z (s z y))) = (L x y (b y (1:X))) :=
  (Eq.symm (e12439 (L x y (b y (1:X))) (y*((b y (1:X))*x)) (L x y (b z (s z y))) (Eq.symm (e12732 y x)) (e21992 x y z)))
theorem e21994 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L ((a x x y)*z) u (b u z)) = (L (z*(a x x y)) u (b u (1:X))) :=
  (e12526 (L ((a x x y)*z) u (b u z)) (L (z*(a x x y)) u (b z (s z u))) (L (z*(a x x y)) u (b u (1:X))) (Eq.symm (e21848 z x y u)) (e21993 (z*(a x x y)) u z))
theorem e21995 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L ((a x x y)*z) u (b u z)) = (u*((b u (a x x y))*z)) :=
  (Eq.symm (e12439 (u*((b u (a x x y))*z)) (L (z*(a x x y)) u (b u (1:X))) (L ((a x x y)*z) u (b u z)) (Eq.symm (e21801 z x y u)) (e21994 x y z u)))
theorem e21996 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (x*((a y y x)*(a z z u))) = (y*((b y (a z z u))*x)) :=
  (e12526 (x*((a y y x)*(a z z u))) (L ((a z z u)*x) y (b y x)) (y*((b y (a z z u))*x)) (Eq.symm (e21800 z u x y y)) (e21995 z u x y))
theorem e21997 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((x*y)*(a z z u)) = (x*(y*(a z z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(y*(a z z u)))) (e21666 x y z u))) (e21170 x y (a z z u))))
theorem e21998 [Identities X] [FlexibleAll X] (x y z : X) : (x*(y*(a x z (b z y)))) = ((x*z)*(b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(j*(a x z (b z y))))) (e3 z y))) (e13156 x z (b z y)))
theorem e21999 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (x*((y*(a x z (b z y)))*(a u u w))) = (((x*z)*(b z y))*(a u u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a u u w))) (e21998 x y z))) (e21997 x (y*(a x z (b z y))) u w)))
theorem e22000 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (x*((y*(a x z (b z y)))*(a u u w))) = ((x*z)*((b z y)*(a u u w))) :=
  (Eq.symm (e12439 ((x*z)*((b z y)*(a u u w))) (((x*z)*(b z y))*(a u u w)) (x*((y*(a x z (b z y)))*(a u u w))) (Eq.symm (e21997 (x*z) (b z y) u w)) (e21999 x y z u w)))
theorem e22001 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (x*(y*((a x z (b z y))*(a u u w)))) = ((x*z)*((b z y)*(a u u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e21997 y (a x z (b z y)) u w))) (e22000 x y z u w))
theorem e22002 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (x*(y*((a x x y)*(a z z u)))) = ((x*x)*((b x y)*(a z z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(y*(j*(a z z u))))) (e17770 x y))) (e22001 x y x z u))
theorem e22003 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((x*x)*((b x y)*(a z z u))) = (x*(x*((b x (a z z u))*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e21996 y x z u))) (e22002 x y z u)))
theorem e22004 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((x*(y*(a z z u)))*w) = ((x*y)*((a z z u)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*w)) (e21997 x y z u))) (e21687 (x*y) z u w))
theorem e22005 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((x*((a y y z)*u))*w) = ((x*u)*((a y y z)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*w)) (Eq.symm (e18732 y z u)))) (e22004 x u y z w))
theorem e22006 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b (x*((a y y z)*(u*w))) ((x*((a y y z)*u))*w)) = (a x ((a y y z)*u) w) :=
  (Eq.symm (Eq.trans (e267 x ((a y y z)*u) w) (congrArg (fun j : X => (b (x*j) ((x*((a y y z)*u))*w))) (e21669 y z u w))))
theorem e22007 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b (x*(y*((a z z u)*w))) ((x*(y*(a z z u)))*w)) = (a x (y*(a z z u)) w) :=
  (Eq.symm (Eq.trans (e267 x (y*(a z z u)) w) (congrArg (fun j : X => (b (x*j) ((x*(y*(a z z u)))*w))) (e21687 y z u w))))
theorem e22008 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b (x*(y*((a z z u)*w))) ((x*y)*((a z z u)*w))) = (a x (y*(a z z u)) w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*((a z z u)*w))) j)) (e22004 x y z u w))) (e22007 x y z u w))
theorem e22009 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x (y*(a z z u)) w) = (a x y ((a z z u)*w)) :=
  (Eq.symm (e13324 x y ((a z z u)*w) (a x (y*(a z z u)) w) (e22008 x y z u w)))
theorem e22010 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x ((a y y z)*u) w) = (a x u ((a y y z)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j w)) (Eq.symm (e18732 y z u)))) (e22009 x u y z w))
theorem e22011 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b (x*((a y y z)*(u*w))) ((x*((a y y z)*u))*w)) = (a x u ((a y y z)*w)) :=
  (e12526 (b (x*((a y y z)*(u*w))) ((x*((a y y z)*u))*w)) (a x ((a y y z)*u) w) (a x u ((a y y z)*w)) (e22006 x y z u w) (e22010 x y z u w))
theorem e22012 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b (x*((a y y z)*(u*w))) ((x*u)*((a y y z)*w))) = (a x u ((a y y z)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*((a y y z)*(u*w))) j)) (e22005 x y z u w))) (e22011 x y z u w))
theorem e22013 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (b (x*(y*z)) (b (a u u w) ((x*y)*((a u u w)*z)))) = (a x y ((a u u w)*z)) :=
  (Eq.symm (e12526 (a x y ((a u u w)*z)) (b (x*((a u u w)*(y*z))) ((x*y)*((a u u w)*z))) (b (x*(y*z)) (b (a u u w) ((x*y)*((a u u w)*z)))) (Eq.symm (e22012 x u w y z)) (e21722 x u w (y*z) ((x*y)*((a u u w)*z)))))
theorem e22014 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y ((a z z u)*w)) = (b (x*(y*w)) ((x*y)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*w)) j)) (e21723 z u (x*y) w))) (e22013 x y w z u)))
theorem e22015 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y ((a z z u)*w)) = (a x y w) :=
  (Eq.symm (e12439 (a x y w) (b (x*(y*w)) ((x*y)*w)) (a x y ((a z z u)*w)) (e267 x y w) (e22014 x y z u w)))
theorem e22016 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x y ((z*z)*u)) = (a x y (z*(z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e13598 z z u))) (e22015 x y z u (z*(z*u))))
theorem e22017 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (L (x*(a y y x)) y y) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y y)) (e17794 y y x))) (e21771 y x))
theorem e22018 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L (((x*x)*y)*(a z z (x*(x*y)))) z z) = ((x*x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (((x*x)*y)*j) z z)) (e22016 z z x y))) (e22017 ((x*x)*y) z))
theorem e22019 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L (((x*x)*(b x y))*(a z z (x*y))) z z) = ((x*x)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (((x*x)*(b x y))*(a z z (x*j))) z z)) (e3 x y))) (e22018 x (b x y) z))
theorem e22020 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L ((x*x)*((b x y)*(a z z (x*y)))) z z) = ((x*x)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z z)) (e21997 (x*x) (b x y) z (x*y)))) (e22019 x y z))
theorem e22021 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L (x*(x*((b x (a y y (x*z)))*z))) y y) = ((x*x)*(b x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y y)) (e22003 x z y (x*z)))) (e22020 x z y))
theorem e22022 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (L (x*y) x (b x (1:X))) = ((x*x)*(b x y)) :=
  (e12526 (L (x*y) x (b x (1:X))) (L (x*(x*((b x (a (1:X) (1:X) (x*y)))*y))) (1:X) (1:X)) ((x*x)*(b x y)) (Eq.symm (e21775 x (1:X) y)) (e22021 x (1:X) y))
theorem e22023 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (x*(L y x (b x (1:X)))) = ((x*x)*(b x y)) :=
  (e21236 x y ((x*x)*(b x y)) (e22022 x y))
theorem e22024 [Identities X] [FlexibleAll X] (x y : X) : (T (b (x*x) (x*(y*x))) x) = (R (T y (x*x)) x x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (x*x) j) x)) (e12435 x y))) (e901 x x y))
theorem e22025 [Identities X] [FlexibleAll X] (x y : X) : (R (T x (y*y)) y y) = (T (L (T x y) y y) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e151 y y x))) (e22024 y x)))
theorem e22026 [Identities X] [FlexibleAll X] (x y z : X) : (R (T x (y*y)) y y) = (L z y y) → (T (T x y) y) = z :=
  fun h1 => (e17236 (T x y) y y y z (Eq.trans (Eq.symm (e22025 x y)) h1))
theorem e22027 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (T (T x y) y) = (T x (y*y)) :=
  (e22026 x y (T x (y*y)) (e21171 (T x (y*y)) y y))
theorem e22028 [Identities X] (x y z u : X) : (x*(T (T y x) z)) = u → ((T y z)*x) = u :=
  fun h1 => (e12580 x (T y z) u (Eq.trans (congrArg (fun j : X => (x*j)) (e63 y z x)) h1))
theorem e22029 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((T x y)*(T (T z x) u)) = w → ((T z u)*(T x y)) = w :=
  fun h1 => (e22028 (T x y) z u w (Eq.trans (congrArg (fun j : X => ((T x y)*(T j u))) (e21042 z x y)) h1))
theorem e22030 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((T x y)*(T z (x*y))) = (T (z*x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e21039 z y x))) (e21168 x y z))
theorem e22031 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((T x (y*z))*(T y z)) = (T ((T x y)*y) z) :=
  (e22029 y z x (y*z) (T ((T x y)*y) z) (e22030 y z (T x y)))
theorem e22032 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((T x (y*z))*(T y z)) = (T (T (x*y) y) z) :=
  (Eq.trans (e22031 x y z) (congrArg (fun j : X => (T j z)) (Eq.symm (e12921 x y))))
theorem e22033 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((T (b x y) (x*z))*(T x z)) = (T y (x*(x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b x y) (x*z))*j)) (e12458 x z))) (e21175 x y (x*z)))
theorem e22034 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T (T ((b x y)*x) x) z) = (T y (x*(x*z))) :=
  (e12526 (T (T ((b x y)*x) x) z) ((T (b x y) (x*z))*(T x z)) (T y (x*(x*z))) (Eq.symm (e22032 (b x y) x z)) (e22033 x y z))
theorem e22035 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T (T (T x y) y) z) = (T x (y*(y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T j y) z)) (Eq.symm (e12473 x y)))) (e22034 y x z))
theorem e22036 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T (T x (y*y)) z) = (T x (y*(y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e22027 x y))) (e22035 x y z))
theorem e22037 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (y*(s z y))) = (T x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e3926 y z))) (e21041 x y (s z y) z))
theorem e22038 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s (T x y) (z*(s y z))) = u → (b (z*(s y z)) x) = u :=
  fun h1 => (e21693 x (z*(s y z)) u (Eq.trans (congrArg (fun j : X => (s j (z*(s y z)))) (e22037 x z y)) h1))
theorem e22039 [Identities X] [FlexibleAll X] (x y : X) : (T (T x y) (s x y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (T x j) (s x y))) (e97 x y))) (e12476 x (s x y)))
theorem e22040 [Identities X] [FlexibleAll X] (x y : X) : (T x y) = ((s x y)*(s x (s x y))) :=
  (Eq.symm (e12463 ((s x y)*(s x (s x y))) (s x y) x (T x y) (e12465 (s x y) x) (e22039 x y)))
theorem e22041 [Identities X] [FlexibleAll X] (x y : X) : (T x y) = ((s x y)*(x*(s y x))) :=
  (Eq.trans (e22040 x y) (congrArg (fun j : X => ((s x y)*j)) (e13231 x y)))
theorem e22042 [Identities X] [FlexibleAll X] (x y : X) : (b (s x y) (T x y)) = (x*(s y x)) :=
  (e12977 (T x y) ((s x y)*(x*(s y x))) (s x y) (x*(s y x)) (e22041 x y) rfl)
theorem e22043 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x y) = z → (T x (T y u)) = z :=
  fun h1 => (e21044 x (T y u) (b u y) z (Eq.trans (congrArg (fun j : X => (T x j)) (e12475 y u)) h1))
theorem e22044 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (T y z)) = ((K x y)*x) :=
  (e22043 x y ((K x y)*x) z (e2563 x y))
theorem e22045 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (K x (T y z)) = (K x y) :=
  (e12612 (K x (T y z)) x (T x (T y z)) (K x y) (Eq.symm (e2563 x (T y z))) (Eq.symm (e22044 x y z)))
theorem e22046 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (K (T x y) z) = (K x (T z u)) :=
  (Eq.symm (e21213 x y (T z u) (K (T x y) z) (e22045 (T x y) z u)))
theorem e22047 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (K x (T y z)) = u → (K x y) = u :=
  fun h1 => (e21213 x (1:X) y u (Eq.trans (e22046 x (1:X) y z) h1))
theorem e22048 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (K x (y*z)) = u → (K x (z*y)) = u :=
  fun h1 => (e22047 x (z*y) z u (Eq.trans (congrArg (fun j : X => (K x j)) (e12464 z y)) h1))
theorem e22049 [Identities X] [FlexibleAll X] (x y : X) : (K x (y*(x*x))) = (K x y) :=
  (Eq.symm (e12439 (K x y) (K x (y*x)) (K x (y*(x*x))) (Eq.symm (e12723 x y)) (e17515 x y x)))
theorem e22050 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (K x ((x*x)*y)) = (K x y) :=
  (e22048 x y (x*x) (K x y) (e22049 x y))
theorem e22051 [Identities X] (x y z u : X) : (((x*y)*z)*(L z y x)) = u → ((x*(y*z))*z) = u :=
  fun h1 => (Eq.symm (e12452 ((x*y)*z) ((x*(y*z))*z) u (Eq.trans (congrArg (fun j : X => (((x*y)*z)*j)) (Eq.symm (e17888 z y x))) h1)))
theorem e22052 [Identities X] [FlexibleAll X] (x y : X) : (((x*y)*y)*(L y y x)) = ((x*y)*(y*y)) :=
  (e21070 (L y y x) (L y y (x*y)) ((x*y)*y) ((x*y)*(y*y)) (Eq.symm (e17897 y x)) (Eq.symm (e30 y y (x*y))))
theorem e22053 [Identities X] [FlexibleAll X] (x y : X) : ((x*(y*y))*y) = ((x*y)*(y*y)) :=
  (e22051 x y y ((x*y)*(y*y)) (e22052 x y))
theorem e22054 [Identities X] [FlexibleAll X] (x y z : X) : (((s x y)*(y*y))*y) = z → (x*(y*y)) = z :=
  fun h1 => (e12650 x y (y*y) z (Eq.trans (Eq.symm (e22053 (s x y) y)) h1))
theorem e22055 [Identities X] [FlexibleAll X] (x : X) : (s x (b x (1:X))) = (x*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e26 x x))) (e12761 x (b x (1:X)))))
theorem e22056 [Identities X] [FlexibleAll X] (x y : X) : (T (b (x*(b y (1:X))) y) y) = (b ((b y (1:X))*x) y) :=
  (Eq.trans (e12461 (x*(b y (1:X))) y) (congrArg (fun j : X => (b j y)) (e17691 x y)))
theorem e22057 [Identities X] [FlexibleAll X] (x y : X) : (T (b x ((s x (b x (1:X)))*y)) x) = (b ((b x (1:X))*(s x y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e20964 x y (b x (1:X))))) (e22056 (s x y) x))
theorem e22058 [Identities X] [FlexibleAll X] (x y : X) : (T (b x ((x*x)*y)) x) = (b ((b x (1:X))*(s x y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b x (j*y)) x)) (e22055 x))) (e22057 x y))
theorem e22059 [Identities X] [FlexibleAll X] (x : X) : (b (b x (1:X)) x) = (x*x) :=
  (Eq.symm (e21071 x (b (x*(b x (1:X))) x) (b (b x (1:X)) x) x (Eq.symm (e26 x x)) (e21306 (b x (1:X)) x)))
theorem e22060 [Identities X] [FlexibleAll X] (x y : X) : (b ((b x (1:X))*(y*x)) x) = (b x (b ((b x (1:X))*y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e12706 x y))) (e12765 ((b x (1:X))*y) x))
theorem e22061 [Identities X] [FlexibleAll X] (x y : X) : ((s x (y*x))*(b (b x (1:X)) x)) = (x*(b x (b ((b x (1:X))*y) x))) :=
  (Eq.trans (e21005 x (y*x) (b x (1:X))) (congrArg (fun j : X => (x*j)) (e22060 x y)))
theorem e22062 [Identities X] [FlexibleAll X] (x y : X) : ((b x (s x y))*(b (b x (1:X)) x)) = (x*(b x (b ((b x (1:X))*y) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (b x (1:X)) x))) (e12881 x y))) (e22061 x y))
theorem e22063 [Identities X] [FlexibleAll X] (x y : X) : (x*(b x (b ((b x (1:X))*y) x))) = ((b x (s x y))*(x*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (s x y))*j)) (e22059 x))) (e22062 x y)))
theorem e22064 [Identities X] [FlexibleAll X] (x y : X) : ((b x (s x y))*(x*x)) = (b ((b x (1:X))*y) x) :=
  (Eq.symm (e12609 x (b ((b x (1:X))*y) x) ((b x (s x y))*(x*x)) (e22063 x y)))
theorem e22065 [Identities X] [FlexibleAll X] (x y : X) : ((b x (x*(s y x)))*(x*x)) = (b ((b x (1:X))*(s x y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x j)*(x*x))) (e13231 x y))) (e22064 x (s x y)))
theorem e22066 [Identities X] [FlexibleAll X] (x y : X) : (b ((b x (1:X))*(s x y)) x) = ((s y x)*(x*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*x))) (e9 x (s y x)))) (e22065 x y)))
theorem e22067 [Identities X] [FlexibleAll X] (x y : X) : (T (b x ((x*x)*y)) x) = ((s y x)*(x*x)) :=
  (e12526 (T (b x ((x*x)*y)) x) (b ((b x (1:X))*(s x y)) x) ((s y x)*(x*x)) (e22058 x y) (e22066 x y))
theorem e22068 [Identities X] [FlexibleAll X] (x y : X) : (T ((b x ((x*x)*y))*x) x) = (((s y x)*(x*x))*x) :=
  (Eq.trans (e12921 (b x ((x*x)*y)) x) (congrArg (fun j : X => (j*x)) (e22067 x y)))
theorem e22069 [Identities X] [FlexibleAll X] (x y : X) : (T (T ((x*x)*y) x) x) = (((s y x)*(x*x))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (Eq.symm (e12473 ((x*x)*y) x)))) (e22068 x y))
theorem e22070 [Identities X] [FlexibleAll X] (x y : X) : (T (T ((x*x)*y) x) x) = (y*(x*x)) :=
  (Eq.symm (e22054 y x (T (T ((x*x)*y) x) x) (Eq.symm (e22069 x y))))
theorem e22071 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((K x (T y z))*u) = w → (u*(K x y)) = w :=
  fun h1 => (e21196 x y u w (Eq.trans (congrArg (fun j : X => (j*u)) (Eq.symm (e22045 x y z))) h1))
theorem e22072 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (b (T (T x y) z) x) = ((K y x)*(K z x)) :=
  (Eq.symm (e22071 z x y (K y x) (b (T (T x y) z) x) (e6250 z x y)))
theorem e22073 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : ((K x ((x*x)*y))*(K x ((x*x)*y))) = (b (y*(x*x)) ((x*x)*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*x)*y))) (e22070 x y))) (e22072 ((x*x)*y) x x)))
theorem e22074 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : ((K x ((x*x)*y))*(K x ((x*x)*y))) = (K (x*x) y) :=
  (Eq.symm (e12439 (K (x*x) y) (b (y*(x*x)) ((x*x)*y)) ((K x ((x*x)*y))*(K x ((x*x)*y))) (e5 (x*x) y) (e22073 x y)))
theorem e22075 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : ((K x y)*(K x ((x*x)*y))) = (K (x*x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K x ((x*x)*y)))) (e22050 x y))) (e22074 x y))
theorem e22076 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : ((K x y)*(K x y)) = (K (x*x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e22050 x y))) (e22075 x y))
theorem e22077 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (K (x*y) z) = u → (K (y*x) z) = u :=
  fun h1 => (e21213 (y*x) y z u (Eq.trans (congrArg (fun j : X => (K j z)) (e12464 y x)) h1))
theorem e22078 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((K x y)*(K x y)) = z → (K (x*x) y) = z :=
  fun h1 => (e22077 x x y z (Eq.trans (Eq.symm (e22076 x y)) h1))
theorem e22079 [Identities X] [FlexibleAll X] (x y : X) : (b x ((b x (1:X))*y)) = ((b x (1:X))*(b x y)) :=
  (e12977 ((b x (1:X))*y) (L (b x y) x (b x (1:X))) x ((b x (1:X))*(b x y)) (Eq.symm (e12530 x y)) (e12732 x (b x y)))
theorem e22080 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(b x (K x y))) = (b x (b x (K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3097 x y))) (e22079 x (K x y))))
theorem e22081 [Identities X] [FlexibleAll X] (x y : X) : (T x y) = (b (b x (1:X)) (K x y)) :=
  (Eq.trans (e10734 x y) (congrArg (fun j : X => (b j (K x y))) (e12528 x)))
theorem e22082 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*(b (z*(T x y)) (K x y))) = u → ((b x (1:X))*(b z (K x y))) = u :=
  fun h1 => (e21023 (K x y) z (b x (1:X)) u (Eq.trans (congrArg (fun j : X => ((K x y)*(b (z*j) (K x y)))) (Eq.symm (e22081 x y))) h1))
theorem e22083 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(b (z*(T x y)) (K x y))) = (b (z*x) (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(b j (K x y)))) (e2442 z x y))) (e12764 (K x y) (z*x)))
theorem e22084 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*(b y (K x z))) = (b (y*x) (K x z)) :=
  (e22082 x z y (b (y*x) (K x z)) (e22083 x z y))
theorem e22085 [Identities X] [FlexibleAll X] (x y : X) : (b (x*x) (K x y)) = (b x (b x (K x y))) :=
  (Eq.symm (e12526 (b x (b x (K x y))) ((b x (1:X))*(b x (K x y))) (b (x*x) (K x y)) (Eq.symm (e22080 x y)) (e22084 x x y)))
theorem e22086 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (b (K x y) (b (K x y) (K (K x y) z))) = (b (K (x*x) y) (K (K x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (K (K x y) z))) (e22076 x y))) (e22085 (K x y) z)))
theorem e22087 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (b (K x y) (b (K x y) (K (K x y) z))) = (b (K (x*x) y) (1:X)) :=
  (Eq.trans (e22086 x y z) (congrArg (fun j : X => (b (K (x*x) y) j)) (e21012 x y z)))
theorem e22088 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (b (K x y) (b (K x y) (K (K x y) z))) = (K y (x*x)) :=
  (e21603 (b (K x y) (b (K x y) (K (K x y) z))) (b (K (x*x) y) (1:X)) (K y (x*x)) y (e22087 x y z) (e2439 y (x*x) (b (b (K x y) (b (K x y) (K (K x y) z))) (1:X))))
theorem e22089 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (b (K x y) (b (K x y) (1:X))) = (K y (x*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) (b (K x y) j))) (e21012 x y (1:X)))) (e22088 x y (1:X)))
theorem e22090 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (b (K x y) (K y x)) = (K y (x*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (K x y) j)) (e2399 x y))) (e22089 x y))
theorem e22091 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : ((K x y)*(K x y)) = (K x (y*y)) :=
  (e13891 y x (K x y) (K x (y*y)) (e22090 y x))
theorem e22092 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (K (x*x) y) = (K x (y*y)) :=
  (e22078 x y (K x (y*y)) (e22091 x y))
theorem e22093 [Identities X] (x y : X) : ((T x y)*(b y (T y (T x y)))) = x :=
  (Eq.symm (e12439 x (s (y*(T x y)) y) ((T x y)*(b y (T y (T x y)))) (Eq.symm (e65 y x)) (e1618 (T x y) y)))
theorem e22094 [Identities X] (x y : X) : ((T x y)*(b y (T y x))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(b y j))) (e1744 y x))) (e22093 x y))
theorem e22095 [Identities X] (x y z : X) : ((T x y)*z) = x → (K y x) = z :=
  fun h1 => (e24 (T x y) (K y x) z (Eq.trans (e2799 x y) (Eq.symm h1)))
theorem e22096 [Identities X] (x y : X) : (b x (T x y)) = (K x y) :=
  (Eq.symm (e22095 y x (b x (T x y)) (Eq.trans (e22094 y x) rfl)))
theorem e22097 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : ((x*x)*(K x (y*y))) = (T (x*x) y) :=
  (e21070 (K x (y*y)) (K (x*x) y) (x*x) (T (x*x) y) (Eq.symm (e22092 x y)) (e22096 (x*x) y))
theorem e22098 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (x*(T x (y*y))) = (T (x*x) y) :=
  (e12930 x x (y*y) (T (x*x) y) (e22097 x y))
theorem e22099 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (x*(K (T y z) u)) = ((K y u)*x) :=
  (e21070 (K (T y z) u) (K y u) x ((K y u)*x) (e21075 y z u) (e21105 x y u))
theorem e22100 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((K x y)*(T x z)) = (T (T x z) y) :=
  (e12439 ((K x y)*(T x z)) ((T x z)*(K (T x z) y)) (T (T x z) y) (Eq.symm (e22099 (T x z) x z y)) (e2349 (T x z) y))
theorem e22101 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((K x y)*(T x z)) = (T (T x y) z) :=
  (Eq.symm (e12439 (T (T x y) z) (T (T x z) y) ((K x y)*(T x z)) (e63 x y z) (e22100 x y z)))
theorem e22102 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((T x y)*(K x z)) = (T (T x z) y) :=
  (e21196 x z (T x y) (T (T x z) y) (e22101 x z y))
theorem e22103 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((T x y)*(T x z)) = (x*(T (T x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e22102 x z y))) (e21018 x (T x z) y)))
theorem e22104 [Twice X] (x y z u : X) : (b x ((K y z)*u)) = (K y z) → u = x :=
  fun h1 => (e12494 u ((K y z)*u) x (Eq.trans (e21105 u y z) (Eq.symm h1)))
theorem e22105 [Identities X] [Twice X] (x y z : X) : (K x y) = (b z y) → (T y x) = z :=
  fun h1 => (e22104 z x y (T y x) (Eq.trans (congrArg (fun j : X => (b z j)) (e2466 x y)) (Eq.symm h1)))
theorem e22106 [Identities X] [Twice X] (x y : X) : (T x (b x (s x y))) = (T x (b y (1:X))) :=
  (e22105 (b x (s x y)) x (T x (b y (1:X))) (e1924 x y))
theorem e22107 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (T x (b y (1:X))) = (T x (s x y)) :=
  (Eq.symm (e12998 x (s x y) (T x (b y (1:X))) (e22106 x y)))
theorem e22108 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (T x (b (s x y) (1:X))) = (T x y) :=
  (Eq.symm (e12439 (T x y) (T x (s x (s x y))) (T x (b (s x y) (1:X))) (Eq.symm (e2265 x y)) (e22107 x (s x y))))
theorem e22109 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (s (T x y) (b (s x y) (1:X))) = (b (b (s x y) (1:X)) x) :=
  (e12962 (T x y) (T x (b (s x y) (1:X))) (b (b (s x y) (1:X)) x) (b (s x y) (1:X)) (Eq.symm (e22108 x y)) (Eq.symm (e12473 x (b (s x y) (1:X)))))
theorem e22110 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (s ((T x y)*(b (1:X) (T x y))) (b (s x y) (T x y))) = (b (b (s x y) (1:X)) x) :=
  (e12526 (s ((T x y)*(b (1:X) (T x y))) (b (s x y) (T x y))) (s (T x y) (b (s x y) (1:X))) (b (b (s x y) (1:X)) x) (e21061 (T x y) (1:X) (s x y)) (e22109 x y))
theorem e22111 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (s ((T x y)*(T x y)) (b (s x y) (T x y))) = (b (b (s x y) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((T x y)*j) (b (s x y) (T x y)))) (e10 (T x y)))) (e22110 x y))
theorem e22112 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (s (x*(T (T x y) y)) (b (s x y) (T x y))) = (b (b (s x y) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (s x y) (T x y)))) (e22103 x y y))) (e22111 x y))
theorem e22113 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (s (x*(T x (y*y))) (b (s x y) (T x y))) = (b (b (s x y) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (b (s x y) (T x y)))) (e22027 x y))) (e22112 x y))
theorem e22114 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (s (T (x*x) y) (b (s x y) (T x y))) = (b (b (s x y) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (s x y) (T x y)))) (e22098 x y))) (e22113 x y))
theorem e22115 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (s (T (x*x) y) (x*(s y x))) = (b (b (s x y) (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T (x*x) y) j)) (e22042 x y))) (e22114 x y))
theorem e22116 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (b (x*(s y x)) (x*x)) = (b (b (s x y) (1:X)) x) :=
  (e22038 (x*x) y x (b (b (s x y) (1:X)) x) (e22115 x y))
theorem e22117 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (b (x*(s (T y x) x)) (x*x)) = (b (b (b y x) (1:X)) x) :=
  (Eq.trans (e22116 x (T y x)) (congrArg (fun j : X => (b (b j (1:X)) x)) (e12756 x y)))
theorem e22118 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (b (b (b x y) (1:X)) y) = (b x (y*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*y))) (e12874 y x))) (e22117 y x)))
theorem e22119 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*z)) = u → (T x (z*y)) = u :=
  fun h1 => (e21044 x (z*y) z u (Eq.trans (congrArg (fun j : X => (T x j)) (e12464 z y)) h1))
theorem e22120 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (b y (1:X)) z)) = u → (T x (z*y)) = u :=
  fun h1 => (e22119 x y z u (Eq.trans (Eq.symm (e14050 x y z)) h1))
theorem e22121 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b y (z*z))) = u → (T x (z*(b y z))) = u :=
  fun h1 => (e22120 x (b y z) z u (Eq.trans (congrArg (fun j : X => (T x j)) (e22118 y z)) h1))
theorem e22122 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((y*y)*(b z u))) = w → (T x (y*(b (b u z) y))) = w :=
  fun h1 => (e22121 x (b u z) y w (Eq.trans (e21091 x u z (y*y)) h1))
theorem e22123 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*(b (b z u) y))) = (T x (y*(y*(b u z)))) :=
  (e22122 x y u z (T x (y*(y*(b u z)))) (e21233 x y (b u z)))
theorem e22124 [Identities X] [FlexibleAll X] (x y : X) : (b (L x x (b y (1:X))) y) = ((b x (1:X))*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e17338 x y))) (e13136 x y))
theorem e22125 [Identities X] [FlexibleAll X] (x y z : X) : ((b (L x x y) z)*(a x x y)) = (b x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a x x y))) (e18838 x z y))) (e21804 (b x z) y x))
theorem e22126 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(z*(a u u w)))) = (T x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e21997 y z u w))) (e21232 x (y*z) u w))
theorem e22127 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(b (L z z u) w))) = (T x (y*(b z w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e22125 z u w))) (e22126 x y (b (L z z u) w) z u)))
theorem e22128 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*((b z (1:X))*u))) = (T x (y*(b z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e22124 z u))) (e22127 x y z (b u (1:X)) u))
theorem e22129 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*(b (b z (1:X)) u))) = (T x (y*(z*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*(j*u)))) (e12437 z))) (e22128 x y (b z (1:X)) u)))
theorem e22130 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b y (b (b z (1:X)) u))) = (T x ((b y (1:X))*(z*u))) :=
  (e14158 x y (b (b z (1:X)) u) (T x ((b y (1:X))*(z*u))) (e22129 x (b y (1:X)) z u))
theorem e22131 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b y (b (b z (1:X)) u))) = (T x (b y (z*u))) :=
  (Eq.symm (e12439 (T x (b y (z*u))) (T x ((b y (1:X))*(z*u))) (T x (b y (b (b z (1:X)) u))) (Eq.symm (e14155 x y (z*u))) (e22130 x y z u)))
theorem e22132 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((b (b y (1:X)) z)*(b u w))) = (T x (b (b w u) (y*z))) :=
  (e12526 (T x ((b (b y (1:X)) z)*(b u w))) (T x (b (b w u) (b (b y (1:X)) z))) (T x (b (b w u) (y*z))) (Eq.symm (e21091 x w u (b (b y (1:X)) z))) (e22131 x (b w u) y z))
theorem e22133 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((b (b y (1:X)) z)*(b u w))) = (T x ((y*z)*(b u w))) :=
  (Eq.symm (e12439 (T x ((y*z)*(b u w))) (T x (b (b w u) (y*z))) (T x ((b (b y (1:X)) z)*(b u w))) (Eq.symm (e21091 x w u (y*z))) (e22132 x y z u w)))
theorem e22134 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (K x (s y z)) = (K x (b z y)) :=
  (Eq.symm (e12526 (K x (b z y)) (K x (T (s y z) y)) (K x (s y z)) (Eq.symm (e5032 x y z)) (e22045 x (s y z) y)))
theorem e22135 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((K x (s y z))*u) = w → (u*(K x (b z y))) = w :=
  fun h1 => (e21196 x (b z y) u w (Eq.trans (congrArg (fun j : X => (j*u)) (Eq.symm (e22134 x y z))) h1))
theorem e22136 [Identities X] (x y z : X) : ((K x (s y x))*(b (s y x) z)) = (b (b x y) z) :=
  (Eq.trans (e2842 x (s y x) z) (congrArg (fun j : X => (b j z)) (e43 y x)))
theorem e22137 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((b (s x y) z)*(K y (b y x))) = (b (b y x) z) :=
  (e22135 y x y (b (s x y) z) (b (b y x) z) (e22136 y x z))
theorem e22138 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (T y z)) = (T x (y*(K u w))) :=
  (e12439 (T x (T y z)) (T x y) (T x (y*(K u w))) (e21042 x y z) (e21030 x y u w))
theorem e22139 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(K z u))) = w → (T x y) = w :=
  fun h1 => (e21044 x y (1:X) w (Eq.trans (e22138 x y (1:X) z u) h1))
theorem e22140 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b (b y z) u)) = w → (T x (b (s z y) u)) = w :=
  fun h1 => (e22139 x (b (s z y) u) y (b y z) w (Eq.trans (congrArg (fun j : X => (T x j)) (e22137 z y u)) h1))
theorem e22141 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (s y z) u)) = (T x (u*(b y z))) :=
  (e22140 x z y u (T x (u*(b y z))) (e21091 x z y u))
theorem e22142 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (y*(b z (1:X)))) = (x*(K x (b z y))) :=
  (Eq.symm (e12439 (x*(K x (b z y))) (T x (b z y)) (T x (y*(b z (1:X)))) (Eq.symm (e2349 x (b z y))) (e21048 x y z)))
theorem e22143 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*(b z (1:X)))) = u → (T x (b z y)) = u :=
  fun h1 => (e12992 x (b z y) u (Eq.trans (Eq.symm (e22142 x y z)) h1))
theorem e22144 [Identities X] [FlexibleAll X] (x y z : X) : (b (s ((b x (1:X))*y) z) (1:X)) = (b (b z (1:X)) ((b y (1:X))*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s j z) (1:X))) (e13108 y x))) (e17040 ((b y (1:X))*x) z))
theorem e22145 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (1:X)) (b (b y (1:X)) ((b z (1:X))*u))) = (b (s (s ((b u (1:X))*z) y) x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x (1:X)) j)) (e22144 u z y))) (e13112 x (s ((b u (1:X))*z) y)))
theorem e22146 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b y (T z u))) = (T x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e4775 y z u))) (e21030 x (b y z) (b (b (b y z) (b y (1:X))) (1:X)) u))
theorem e22147 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b y (b (s z u) (1:X)))) = (T x (b y (b (b u z) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b y j))) (e19171 u z))) (e22146 x y (b (b u z) (1:X)) (b u (1:X))))
theorem e22148 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (y*(b (z*u) y)) (1:X))) = (T x (b (b z y) (b (s y u) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j (1:X)))) (e21005 y u z))) (e18715 x (s y u) (b z y)))
theorem e22149 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (s y z) (1:X))) = u → (T x (b y z)) = u :=
  fun h1 => (e21188 x z y u (Eq.trans (Eq.symm (e1752 x y z)) h1))
theorem e22150 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (y*(b z y)) (1:X))) = u → (T x (b y (b y z))) = u :=
  fun h1 => (e22149 x y (b y z) u (Eq.trans (congrArg (fun j : X => (T x (b j (1:X)))) (e12762 y z)) h1))
theorem e22151 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b (b y z) (b (s z u) (1:X)))) = w → (T x (b z (b z (y*u)))) = w :=
  fun h1 => (e22150 x z (y*u) w (Eq.trans (e22148 x z y u) h1))
theorem e22152 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b (b y z) (b (b u z) (1:X)))) = w → (T x (b z (b z (y*u)))) = w :=
  fun h1 => (e22151 x y z u w (Eq.trans (e22147 x (b y z) z u) h1))
theorem e22153 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b (b y z) (b z u))) = w → (T x (b z (b z (y*u)))) = w :=
  fun h1 => (e22152 x y z u w (Eq.trans (e21088 x (b y z) u z) h1))
theorem e22154 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b y (b y (z*u)))) = (T x ((b y u)*(b y z))) :=
  (e22153 x z y u (T x ((b y u)*(b y z))) (e21091 x z y (b y u)))
theorem e22155 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (b y (1:X)) (b (b y (1:X)) ((b z (1:X))*u)))) = (T x ((b (b y (1:X)) u)*(b (s z y) (1:X)))) :=
  (Eq.trans (e22154 x (b y (1:X)) (b z (1:X)) u) (congrArg (fun j : X => (T x ((b (b y (1:X)) u)*j))) (e13112 y z)))
theorem e22156 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (s (s ((b y (1:X))*z) u) u) (1:X))) = (T x ((b (b u (1:X)) y)*(b (s z u) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e22145 u u z y))) (e22155 x u z y))
theorem e22157 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((b (b y (1:X)) z)*(b (s u y) (1:X)))) = (T x ((1:X)*(b (s ((b z (1:X))*u) y) y))) :=
  (Eq.symm (e12526 (T x ((1:X)*(b (s ((b z (1:X))*u) y) y))) (T x (b (s (s ((b z (1:X))*u) y) y) (1:X))) (T x ((b (b y (1:X)) z)*(b (s u y) (1:X)))) (Eq.symm (e22141 x (s ((b z (1:X))*u) y) y (1:X))) (e22156 x z u y)))
theorem e22158 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((b (b y (1:X)) z)*(b (s u y) (1:X)))) = (T x ((1:X)*(y*(b ((b z (1:X))*u) y)))) :=
  (Eq.trans (e22157 x y z u) (congrArg (fun j : X => (T x ((1:X)*j))) (e12763 ((b z (1:X))*u) y)))
theorem e22159 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((b (b y (1:X)) z)*(b (s u y) (1:X)))) = (T x (y*(b ((b z (1:X))*u) y))) :=
  (Eq.trans (e22158 x y z u) (congrArg (fun j : X => (T x j)) (e8 (y*(b ((b z (1:X))*u) y)))))
theorem e22160 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b ((b y (1:X))*z) u)) = (T x (u*((b z (1:X))*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (u*j))) (e13108 y z))) (e21048 x u ((b y (1:X))*z))))
theorem e22161 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((y*y)*((b z (1:X))*u))) = w → (T x (y*(b ((b u (1:X))*z) y))) = w :=
  fun h1 => (e22121 x ((b u (1:X))*z) y w (Eq.trans (e22160 x u z (y*y)) h1))
theorem e22162 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(z*u))) = w → (T x (y*(u*z))) = w :=
  fun h1 => (e22139 x (y*(u*z)) z u w (Eq.trans (congrArg (fun j : X => (T x j)) (e3019 y u z)) h1))
theorem e22163 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((y*y)*(z*u))) = (T x (y*(y*(u*z)))) :=
  (e22162 x (y*y) u z (T x (y*(y*(u*z)))) (e21233 x y (u*z)))
theorem e22164 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*(b ((b z (1:X))*u) y))) = (T x (y*(y*(z*(b u (1:X)))))) :=
  (e22161 x y u z (T x (y*(y*(z*(b u (1:X)))))) (e22163 x y (b u (1:X)) z))
theorem e22165 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((b (b y (1:X)) z)*(b (s u y) (1:X)))) = (T x (y*(y*(z*(b u (1:X)))))) :=
  (e12526 (T x ((b (b y (1:X)) z)*(b (s u y) (1:X)))) (T x (y*(b ((b z (1:X))*u) y))) (T x (y*(y*(z*(b u (1:X)))))) (e22159 x y z u) (e22164 x y z u))
theorem e22166 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (s y z) (b (b z (1:X)) u))) = (T x (z*(z*(u*(b y (1:X)))))) :=
  (e22143 x (b (b z (1:X)) u) (s y z) (T x (z*(z*(u*(b y (1:X)))))) (e22165 x z u y))
theorem e22167 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((b (b y (1:X)) z)*(b u y))) = (T x (y*(y*(z*(b u (1:X)))))) :=
  (e12526 (T x ((b (b y (1:X)) z)*(b u y))) (T x (b (s u y) (b (b y (1:X)) z))) (T x (y*(y*(z*(b u (1:X)))))) (Eq.symm (e22141 x u y (b (b y (1:X)) z))) (e22166 x u y z))
theorem e22168 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((y*y)*(b z u))) = (T x (y*(b (b u z) y))) :=
  (Eq.symm (e22121 x (b u z) y (T x ((y*y)*(b z u))) (e21091 x u z (y*y))))
theorem e22169 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*(y*(z*(b u (1:X)))))) = (T x ((y*y)*(b u z))) :=
  (e12526 (T x (y*(y*(z*(b u (1:X)))))) (T x ((y*y)*((b u (1:X))*z))) (T x ((y*y)*(b u z))) (Eq.symm (e22163 x y (b u (1:X)) z)) (e22128 x (y*y) u z))
theorem e22170 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*(y*(z*(b u (1:X)))))) = (T x (y*(b (b z u) y))) :=
  (Eq.symm (e12439 (T x (y*(b (b z u) y))) (T x ((y*y)*(b u z))) (T x (y*(y*(z*(b u (1:X)))))) (Eq.symm (e22168 x y u z)) (e22169 x y z u)))
theorem e22171 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((b (b y (1:X)) z)*(b u y))) = (T x (y*(b (b z u) y))) :=
  (e12526 (T x ((b (b y (1:X)) z)*(b u y))) (T x (y*(y*(z*(b u (1:X)))))) (T x (y*(b (b z u) y))) (e22167 x y z u) (e22170 x y z u))
theorem e22172 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((y*z)*(b u y))) = (T x (y*(b (b z u) y))) :=
  (e12526 (T x ((y*z)*(b u y))) (T x ((b (b y (1:X)) z)*(b u y))) (T x (y*(b (b z u) y))) (Eq.symm (e22133 x y z u y)) (e22171 x y z u))
theorem e22173 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((y*z)*(b u y))) = (T x (y*(y*(b u z)))) :=
  (Eq.symm (e12439 (T x (y*(y*(b u z)))) (T x (y*(b (b z u) y))) (T x ((y*z)*(b u y))) (Eq.symm (e22123 x y z u)) (e22172 x y z u)))
theorem e22174 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*(y*(b z (b y u))))) = (T x (u*(b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (j*(b z y)))) (e3 y u))) (e22173 x y (b y u) z)))
theorem e22175 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(y*(z*(z*(b u (b z w))))))) = (T (T x (y*y)) (w*(b u z))) :=
  (e12526 (T x (y*(y*(z*(z*(b u (b z w))))))) (T (T x (y*y)) (z*(z*(b u (b z w))))) (T (T x (y*y)) (w*(b u z))) (Eq.symm (e22036 x y (z*(z*(b u (b z w)))))) (e22174 (T x (y*y)) z u w))
theorem e22176 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(y*(z*(z*(b u (b z w))))))) = (T x (y*(y*(w*(b u z))))) :=
  (Eq.symm (e12439 (T x (y*(y*(w*(b u z))))) (T (T x (y*y)) (w*(b u z))) (T x (y*(y*(z*(z*(b u (b z w))))))) (Eq.symm (e22036 x y (w*(b u z)))) (e22175 x y z u w)))
theorem e22177 [Identities X] [FlexibleAll X] (x y : X) : (b (s x (b y (1:X))) (L (s x (b y (1:X))) y (b y (1:X)))) = (b (b (x*y) (s x (b y (1:X)))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b j (s x (b y (1:X)))) (1:X))) (e13369 x y))) (e17008 (s x (b y (1:X))) y (b y (1:X)))))
theorem e22178 [Identities X] [FlexibleAll X] (x y : X) : (b (s x (b y (1:X))) (L (s x (b y (1:X))) y (b y (1:X)))) = (b (a y (b y (1:X)) x) (1:X)) :=
  (Eq.trans (e22177 x y) (congrArg (fun j : X => (b j (1:X))) (e18510 x y)))
theorem e22179 [Identities X] [FlexibleAll X] (x y : X) : (b (s x (b y (1:X))) (L (s x (b y (1:X))) y (b y (1:X)))) = (a x y (b y (1:X))) :=
  (Eq.symm (e12439 (a x y (b y (1:X))) (b (a y (b y (1:X)) x) (1:X)) (b (s x (b y (1:X))) (L (s x (b y (1:X))) y (b y (1:X)))) (Eq.symm (e17010 y x)) (e22178 x y)))
theorem e22180 [Identities X] [FlexibleAll X] (x y : X) : (b (s x (b y (1:X))) (x*y)) = (a x y (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x (b y (1:X))) j)) (e13369 x y))) (e22179 x y))
theorem e22181 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(b y z)) z) = (b z (y*(b x z))) :=
  (Eq.symm (e12977 (y*(b x z)) ((s z (b y z))*(b x z)) z (b (x*(b y z)) z) (Eq.symm (e569 z y (b x z))) (Eq.symm (e21005 z (b y z) x))))
theorem e22182 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(L (b x (1:X)) y z)) (1:X)) = (b x (b (L (b x (1:X)) y z) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e318 x y z))) (e13113 (L (b x (1:X)) y z) x))
theorem e22183 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(L (b x (1:X)) y z)) (1:X)) = (b x (R x (b y (1:X)) (b z (1:X)))) :=
  (Eq.trans (e22182 x y z) (congrArg (fun j : X => (b x j)) (Eq.symm (e13119 x y z))))
theorem e22184 [Identities X] [FlexibleAll X] (x y : X) : (b ((s x (b y (1:X)))*(L (b (s x (b y (1:X))) (1:X)) y x)) (1:X)) = (b (s x (b y (1:X))) (s (1:X) ((b y (1:X))*(b x (1:X))))) :=
  (Eq.trans (e22183 (s x (b y (1:X))) y x) (congrArg (fun j : X => (b (s x (b y (1:X))) j)) (e1635 x (b y (1:X)) (1:X))))
theorem e22185 [Identities X] [FlexibleAll X] (x y : X) : (b ((s x (b y (1:X)))*(L (b y (b x (1:X))) y x)) (1:X)) = (b (s x (b y (1:X))) (s (1:X) ((b y (1:X))*(b x (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s x (b y (1:X)))*(L j y x)) (1:X))) (e13113 x y))) (e22184 x y))
theorem e22186 [Identities X] [FlexibleAll X] (x y : X) : (b (s x (b y (1:X))) (s (1:X) ((b y (1:X))*(b x (1:X))))) = (b ((s x (b y (1:X)))*(b (x*y) (1:X))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s x (b y (1:X)))*j) (1:X))) (e212 y x (1:X)))) (e22185 x y)))
theorem e22187 [Identities X] [FlexibleAll X] (x y : X) : (b (s x (b y (1:X))) (s (1:X) ((b y (1:X))*(b x (1:X))))) = (b (1:X) ((x*y)*(b (s x (b y (1:X))) (1:X)))) :=
  (Eq.symm (e12439 (b (1:X) ((x*y)*(b (s x (b y (1:X))) (1:X)))) (b ((s x (b y (1:X)))*(b (x*y) (1:X))) (1:X)) (b (s x (b y (1:X))) (s (1:X) ((b y (1:X))*(b x (1:X))))) (Eq.symm (e22181 (s x (b y (1:X))) (x*y) (1:X))) (e22186 x y)))
theorem e22188 [Identities X] [FlexibleAll X] (x y : X) : (b (s x (b y (1:X))) (s (1:X) ((b y (1:X))*(b x (1:X))))) = (b (1:X) ((x*y)*(b y (b x (1:X))))) :=
  (Eq.trans (e22187 x y) (congrArg (fun j : X => (b (1:X) ((x*y)*j))) (e13113 x y)))
theorem e22189 [Identities X] [FlexibleAll X] (x y : X) : (b (s x (b y (1:X))) (s (1:X) ((b y (1:X))*(b x (1:X))))) = ((x*y)*(b y (b x (1:X)))) :=
  (Eq.symm (e12439 ((x*y)*(b y (b x (1:X)))) (b (1:X) ((x*y)*(b y (b x (1:X))))) (b (s x (b y (1:X))) (s (1:X) ((b y (1:X))*(b x (1:X))))) (Eq.symm (e10 ((x*y)*(b y (b x (1:X)))))) (e22188 x y)))
theorem e22190 [Identities X] [FlexibleAll X] (x y : X) : (b (s x (b y (1:X))) (s (1:X) (b (x*y) (1:X)))) = ((x*y)*(b y (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x (b y (1:X))) (s (1:X) j))) (e13109 y x))) (e22189 x y))
theorem e22191 [Identities X] [FlexibleAll X] (x y : X) : (b (s x (b y (1:X))) (x*y)) = ((x*y)*(b y (b x (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x (b y (1:X))) j)) (e165 (1:X) (x*y)))) (e22190 x y))
theorem e22192 [Identities X] [FlexibleAll X] (x y : X) : ((x*y)*(b y (b x (1:X)))) = (a x y (b y (1:X))) :=
  (Eq.symm (e12526 (a x y (b y (1:X))) (b (s x (b y (1:X))) (x*y)) ((x*y)*(b y (b x (1:X)))) (Eq.symm (e22180 x y)) (e22191 x y)))
theorem e22193 [Identities X] [FlexibleAll X] (x y : X) : (b (x*y) (a y y x)) = (b y (b x (1:X))) :=
  (e12977 (a y y x) (a x y (b y (1:X))) (x*y) (b y (b x (1:X))) (Eq.symm (e17036 x y)) (e22192 x y))
theorem e22194 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((y*z)*((y*z)*(b u (b z (b y (1:X))))))) = (T x ((a z z y)*(b u (y*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((y*z)*((y*z)*(b u j))))) (e22193 y z))) (e22174 x (y*z) u (a z z y)))
theorem e22195 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((y*z)*((y*z)*(b u (b z (b y (1:X))))))) = (T x (b u (y*z))) :=
  (Eq.symm (e12439 (T x (b u (y*z))) (T x ((a z z y)*(b u (y*z)))) (T x ((y*z)*((y*z)*(b u (b z (b y (1:X))))))) (Eq.symm (e20327 x z y (b u (y*z)))) (e22194 x y z u)))
theorem e22196 [Identities X] (x y z u w : X) : (T (T (T x y) z) u) = w → (T (T (T x z) y) u) = w :=
  fun h1 => (e12472 (T x z) u y w (Eq.trans (e5687 x z u y) h1))
theorem e22197 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (T (T x (y*y)) z) u) = (T (T x z) (y*(y*u))) :=
  (e22196 x z (y*y) u (T (T x z) (y*(y*u))) (e22036 (T x z) y u))
theorem e22198 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (T x (y*(y*z))) u) = (T (T x z) (y*(y*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (e22036 x y z))) (e22197 x y z u))
theorem e22199 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*((T z u)*w))) = (T x (y*(z*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e2695 z w u))) (e21032 x y (z*w) (b (b (z*w) w) (1:X)) u))
theorem e22200 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (x*(L (b x (1:X)) y z)) = (a (b x (1:X)) y z) :=
  (e12439 (x*(L (b x (1:X)) y z)) (b (b x (1:X)) (L (b x (1:X)) y z)) (a (b x (1:X)) y z) (Eq.symm (e12872 x y z)) (e21745 (b x (1:X)) y z))
theorem e22201 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (L x (b y (1:X)) (b z (1:X))) u) = ((a (b x (1:X)) y z)*(b x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x u))) (e22200 x y z))) (e21934 x y z u)))
theorem e22202 [Identities X] (x y z u w v5 : X) : (b x y) = ((L z u w)*(b z (b (L z u w) v5))) → (x*(b z v5)) = y :=
  fun h1 => (e12776 x y (L z u w) (b z v5) (Eq.trans h1 (Eq.symm (congrArg (fun j : X => ((L z u w)*j)) (e9143 z u w v5)))))
theorem e22203 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((a x y z)*(b z u)) = (b (L z y x) u) :=
  (e22202 (a x y z) (b (L z y x) u) z y x u (Eq.symm (e21961 z y x (b (L z y x) u))))
theorem e22204 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a (b x (1:X)) (b y (1:X)) z) = (a (b z (1:X)) y x) :=
  (Eq.symm (e12612 (a (b z (1:X)) y x) (b z (1:X)) (b (L z (b y (1:X)) (b x (1:X))) (1:X)) (a (b x (1:X)) (b y (1:X)) z) (Eq.symm (e22201 z y x (1:X))) (e22203 (b x (1:X)) (b y (1:X)) z (1:X))))
theorem e22205 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x y) z (T u (b x (1:X)))) = (a (s y x) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z u)) (e12803 x y))) (e20432 (b x y) (b x (1:X)) z u)))
theorem e22206 [Identities X] [FlexibleAll X] (x y z : X) : (x*(L (b x (1:X)) y (b z (1:X)))) = (b (R x (b y (1:X)) z) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x (b y (1:X)) j) x)) (e12437 z))) (e20085 x y (b z (1:X)))))
theorem e22207 [Identities X] [FlexibleAll X] (x y z : X) : (x*(L (b x (1:X)) (b y (1:X)) (b z (1:X)))) = (b (R x y z) x) :=
  (Eq.trans (e22206 x (b y (1:X)) z) (congrArg (fun j : X => (b (R x j z) x)) (e12437 y)))
theorem e22208 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L ((x*(a y y x))*(L (b (x*(a y y x)) (1:X)) z u)) y y) = (x*(L (b (L (x*(a y y x)) y y) (1:X)) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (b (L (x*(a y y x)) y y) (1:X)) z u))) (e22017 x y))) (e226 (x*(a y y x)) y y z u)))
theorem e22209 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L ((x*(a y y x))*(L (b (x*(a y y x)) (1:X)) z u)) y y) = (x*(L (b x (1:X)) z u)) :=
  (Eq.trans (e22208 x y z u) (congrArg (fun j : X => (x*(L (b j (1:X)) z u))) (e22017 x y)))
theorem e22210 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (x*((a y y x)*(L (b (a y y x) (b x (1:X))) z u))) y y) = (x*(L (b x (1:X)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y y)) (e214 x (a y y x) (1:X) z u))) (e22209 x y z u))
theorem e22211 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (x*(L ((a y y x)*(b (a y y x) (b x (1:X)))) z u)) y y) = (x*(L (b x (1:X)) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) y y)) (Eq.symm (e21769 y x (b (a y y x) (b x (1:X))) z u)))) (e22210 x y z u))
theorem e22212 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (x*(L (b x (1:X)) y z)) u u) = (x*(L (b x (1:X)) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*(L j y z)) u u)) (e3 (a u u x) (b x (1:X))))) (e22211 x u y z))
theorem e22213 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (b (R x y z) x) u u) = (x*(L (b x (1:X)) (b y (1:X)) (b z (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u u)) (e22207 x y z))) (e22212 x (b y (1:X)) (b z (1:X)) u))
theorem e22214 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (b (R x y z) x) u u) = (b (R x y z) x) :=
  (e21603 (L (b (R x y z) x) u u) (x*(L (b x (1:X)) (b y (1:X)) (b z (1:X)))) (b (R x y z) x) (b (L (b (R x y z) x) u u) (1:X)) (e22213 x y z u) (e22213 x y z (b (L (b (R x y z) x) u u) (1:X))))
theorem e22215 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (b (L x y z) x) u u) = (b (R x y z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j x) u u)) (e21171 x y z))) (e22214 x y z u))
theorem e22216 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (b (L x y z) x) u u) = (b (L x y z) x) :=
  (e21603 (L (b (L x y z) x) u u) (b (R x y z) x) (b (L x y z) x) (b (L (b (L x y z) x) u u) (1:X)) (e22215 x y z u) (e22215 x y z (b (L (b (L x y z) x) u u) (1:X))))
theorem e22217 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y z) = (L (b (L z y x) z) (L z y x) (b z (x*(y*z)))) :=
  (e12439 (a x y z) (b (x*(y*z)) ((x*y)*z)) (L (b (L z y x) z) (L z y x) (b z (x*(y*z)))) (e267 x y z) (e21854 z y x))
theorem e22218 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((L x y z)*(a z y x)) = x :=
  (e21070 (a z y x) (L (b (L x y z) x) (L x y z) (b x (z*(y*x)))) (L x y z) x (e22217 z y x) (Eq.symm (e21944 x y z (b x (z*(y*x))))))
theorem e22219 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x x (b (L y z u) y)) = (1:X) :=
  (Eq.symm (e12426 (L (b (L y z u) y) x x) (b (L y z u) y) (a x x (b (L y z u) y)) (e22216 y z u x) (e22218 (b (L y z u) y) x x)))
theorem e22220 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x x (a y z u)) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x x j)) (Eq.symm (e21945 y z u)))) (e22219 x u z y))
theorem e22221 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((a x y z)*((a z y x)*u)) = u :=
  (Eq.symm (e12442 (a z y x) u ((a x y z)*((a z y x)*u)) (e21963 z y x ((a z y x)*u))))
theorem e22222 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((a (a x y z) u u)*(1:X)) = (1:X) :=
  (Eq.symm (e12426 (a u u (a x y z)) (1:X) ((a (a x y z) u u)*(1:X)) (e22220 u x y z) (e22221 u u (a x y z) (1:X))))
theorem e22223 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (a x y z) u u) = (1:X) :=
  (e111 (a (a x y z) u u) (1:X) (e22222 x y z u))
theorem e22224 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b (b (a x y z) u) (1:X)) = (b u (a x y z)) :=
  (e12977 (1:X) (a (a x y z) (b (a x y z) u) (b (a x y z) u)) (b (a x y z) u) (b u (a x y z)) (Eq.symm (e22223 x y z (b (a x y z) u))) (Eq.symm (e21494 (a x y z) u)))
theorem e22225 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b ((a x y z)*u) (1:X)) = (b u (a z y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e21963 z y x u))) (e22224 z y x u))
theorem e22226 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b x (L x y z))*u) (1:X)) = ((b u (1:X))*(b (L x y z) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b u (1:X))*j)) (e5925 x y z))) (e13109 u (b x (L x y z)))))
theorem e22227 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b ((b x (L x y z))*u) (1:X)) = ((b u (1:X))*(a z y x)) :=
  (Eq.trans (e22226 x y z u) (congrArg (fun j : X => ((b u (1:X))*j)) (Eq.symm (e21945 z y x))))
theorem e22228 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((b (a x y z) (1:X))*u) = ((b z (L z y x))*u) :=
  (e21644 ((b z (L z y x))*u) u (a x y z) (e22227 z y x u))
theorem e22229 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (((b x (L x y z))*u)*(b u (1:X))) = (L (b (a z y x) (1:X)) u (b u (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b u (1:X)))) (e22228 z y x u))) (e12698 (b (a z y x) (1:X)) u))
theorem e22230 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (b (a x y z) (1:X)) u (b u (1:X))) = (L (b z (L z y x)) u (b u (1:X))) :=
  (Eq.symm (e18681 (b z (L z y x)) u (L (b (a x y z) (1:X)) u (b u (1:X))) (e22229 z y x u)))
theorem e22231 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (b x (L x y z)) u (b u (1:X))) = (u*(b ((a z y x)*u) (1:X))) :=
  (Eq.symm (e12526 (u*(b ((a z y x)*u) (1:X))) (L (b (a z y x) (1:X)) u (b u (1:X))) (L (b x (L x y z)) u (b u (1:X))) (Eq.symm (e17043 (a z y x) u)) (e22230 z y x u)))
theorem e22232 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (L (x*(L (b x (1:X)) y z)) u (b u (1:X))) = (u*(b ((a z y (b x (1:X)))*u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u (b u (1:X)))) (e12872 x y z))) (e22231 (b x (1:X)) y z u))
theorem e22233 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (b x (y*(L (b y x) z u))) w (b w (1:X))) = (w*(b ((a u z (b (b x y) (1:X)))*w) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j w (b w (1:X)))) (e220 x y z u))) (e22232 (b x y) z u w))
theorem e22234 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (x*(b ((a y z (b u w))*x) (1:X))) (b u w) u) = (L (b w (u*(L (b u w) z y))) x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b u w) u)) (e22231 (b u w) z y x))) (e216 u w (L (b u w) z y) x (b x (1:X))))
theorem e22235 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (x*(b ((a y z (b u w))*x) (1:X))) (b u w) u) = (x*(b ((a y z (b (b w u) (1:X)))*x) (1:X))) :=
  (Eq.symm (e12439 (x*(b ((a y z (b (b w u) (1:X)))*x) (1:X))) (L (b w (u*(L (b u w) z y))) x (b x (1:X))) (L (x*(b ((a y z (b u w))*x) (1:X))) (b u w) u) (Eq.symm (e22233 w u z y x)) (e22234 x y z u w)))
theorem e22236 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (x*(b x (a (b y z) u w))) (b y z) y) = (x*(b ((a w u (b (b z y) (1:X)))*x) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*j) (b y z) y)) (e22225 w u (b y z) x))) (e22235 x w u y z))
theorem e22237 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (a (b x y) z u) (b x y) x) = (w*(b ((a u z (b (b y x) (1:X)))*w) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b x y) x)) (e3 w (a (b x y) z u)))) (e22236 w x y z u))
theorem e22238 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (x*(b ((a y z (b (b u w) (1:X)))*x) (1:X))) = (a (b w u) z y) :=
  (Eq.symm (e12526 (a (b w u) z y) (L (a (b w u) z y) (b w u) w) (x*(b ((a y z (b (b u w) (1:X)))*x) (1:X))) (Eq.symm (e21583 (b w u) z y w)) (e22237 w u z y x)))
theorem e22239 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (x*(b x (a (b (b y z) (1:X)) u w))) = (a (b z y) u w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e22225 w u (b (b y z) (1:X)) x))) (e22238 x w u y z))
theorem e22240 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (b (b x y) (1:X)) z u) = (a (b y x) z u) :=
  (e12609 (1:X) (a (b (b x y) (1:X)) z u) (a (b y x) z u) (e22239 (1:X) x y z u))
theorem e22241 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (L x (b y (1:X)) (b z (1:X))) = (b (L (b x (1:X)) y z) (1:X)) :=
  (Eq.symm (e12526 (b (L (b x (1:X)) y z) (1:X)) (R x (b y (1:X)) (b z (1:X))) (L x (b y (1:X)) (b z (1:X))) (Eq.symm (e13119 x y z)) (e21171 x (b y (1:X)) (b z (1:X)))))
theorem e22242 [Identities X] (x y : X) : ((K (s x y) y)*(s x y)) = (b y x) :=
  (Eq.symm (e12952 x y ((K (s x y) y)*(s x y)) (e2563 (s x y) y)))
theorem e22243 [Twice X] (x y z : X) : (s (x*(K y z)) x) = (K y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(K y z)) j)) (e21014 x y z))) (e450 x (K y z)))
theorem e22244 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((K (s x y) z)*u) = (u*(K (b y x) z)) :=
  (e21071 (K (s x y) z) (K (b y x) z) (u*(K (b y x) z)) u (e21190 x y z) (e22243 u (b y x) z))
theorem e22245 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (b (s x y) (b y x)) = (K (b y x) y) :=
  (e12977 (b y x) ((K (s x y) y)*(s x y)) (s x y) (K (b y x) y) (Eq.symm (e22242 x y)) (Eq.symm (e22244 x y y (s x y))))
theorem e22246 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (b (b x y) (K (b x y) x)) = (b (s y x) (1:X)) :=
  (e12977 (K (b x y) x) (b (s y x) (b x y)) (b x y) (b (s y x) (1:X)) (Eq.symm (e22245 y x)) (e5607 x y))
theorem e22247 [Identities X] [FlexibleAll X] [Twice X] (x y : X) : (b (b x y) (K y x)) = (b (s y x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x y) j)) (e12584 x y))) (e22246 x y))
theorem e22248 [Identities X] (x y z u : X) : ((T x y)*(R (b x (K y x)) z u)) = (T (x*(R (b x (1:X)) z u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(R j z u))) (e2949 x y))) (e553 x y z u))
theorem e22249 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*(b y (K z y))) = (b ((T y z)*x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e2949 y z))) (e13109 x (T y z)))
theorem e22250 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (b y (K z y))) (1:X)) = (s (T y z) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x j) (1:X))) (e2949 y z))) (e13114 x (T y z)))
theorem e22251 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((b (R (b x (K y x)) z u) (1:X))*(b x (K y x))) (1:X)) = (s (T x y) (b (R (b x (K y x)) z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e12823 (b x (K y x)) z u)))) (e22250 (R (b x (K y x)) z u) x y))
theorem e22252 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b ((T x y)*(R (b x (K y x)) z u)) (1:X)) (1:X)) = (s (T x y) (b (R (b x (K y x)) z u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e22249 (R (b x (K y x)) z u) x y))) (e22251 x y z u))
theorem e22253 [Identities X] [FlexibleAll X] (x y z u : X) : (s (T x y) (b (R (b x (K y x)) z u) (1:X))) = ((T x y)*(R (b x (K y x)) z u)) :=
  (Eq.symm (e17109 ((T x y)*(R (b x (K y x)) z u)) (s (T x y) (b (R (b x (K y x)) z u) (1:X))) (e22252 x y z u)))
theorem e22254 [Identities X] [FlexibleAll X] (x y z u : X) : (s (T x y) (b (R (b x (K y x)) z u) (1:X))) = (T (x*(R (b x (1:X)) z u)) y) :=
  (Eq.symm (e12439 (T (x*(R (b x (1:X)) z u)) y) ((T x y)*(R (b x (K y x)) z u)) (s (T x y) (b (R (b x (K y x)) z u) (1:X))) (Eq.symm (e22248 x y z u)) (e22253 x y z u)))
theorem e22255 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s (T x y) (b (L (b x (K y x)) z u) (1:X))) = (T (x*(R (b x (1:X)) z u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) (b j (1:X)))) (e21171 (b x (K y x)) z u))) (e22254 x y z u))
theorem e22256 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s (T x y) (b (L (b x (K y x)) z u) (1:X))) = (T (x*(L (b x (1:X)) z u)) y) :=
  (Eq.trans (e22255 x y z u) (congrArg (fun j : X => (T (x*j) y)) (e21171 (b x (1:X)) z u)))
theorem e22257 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s (s x y) (b (L (b (b y x) (K (b x (1:X)) (b y x))) z u) (1:X))) = (T ((b y x)*(L (b (b y x) (1:X)) z u)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b (L (b (b y x) (K (b x (1:X)) (b y x))) z u) (1:X)))) (e12798 y x))) (e22256 (b y x) (b x (1:X)) z u))
theorem e22258 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (s (s x y) (b (L (b (b y x) (K x (b x y))) z u) (1:X))) = (T ((b y x)*(L (b (b y x) (1:X)) z u)) (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s x y) (b (L (b (b y x) j) z u) (1:X)))) (e12972 x y x))) (e22257 x y z u))
theorem e22259 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T ((b x y)*(L (b (b x y) (1:X)) z u)) (b y (1:X))) = (s (s y x) (b (L (b (b x y) (K y x)) z u) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (s y x) (b (L (b (b x y) j) z u) (1:X)))) (e12514 y x))) (e22258 y x z u)))
theorem e22260 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T ((b x y)*(L (b (b x y) (1:X)) z u)) (b y (1:X))) = (s (s y x) (b (L (b (s y x) (1:X)) z u) (1:X))) :=
  (Eq.trans (e22259 x y z u) (congrArg (fun j : X => (s (s y x) (b (L j z u) (1:X)))) (e22247 x y)))
theorem e22261 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T ((b x y)*(L (b (b x y) (1:X)) z u)) (b y (1:X))) = (s (s y x) (L (s y x) (b z (1:X)) (b u (1:X)))) :=
  (Eq.trans (e22260 x y z u) (congrArg (fun j : X => (s (s y x) j)) (Eq.symm (e22241 (s y x) z u))))
theorem e22262 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y z) = (s z (L z y x)) :=
  (Eq.symm (e12439 (s z (L z y x)) (b (L z y x) z) (a x y z) (e5824 z y x) (e21945 x y z)))
theorem e22263 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T ((b x y)*(L (b (b x y) (1:X)) z u)) (b y (1:X))) = (a (b u (1:X)) (b z (1:X)) (s y x)) :=
  (e12439 (T ((b x y)*(L (b (b x y) (1:X)) z u)) (b y (1:X))) (s (s y x) (L (s y x) (b z (1:X)) (b u (1:X)))) (a (b u (1:X)) (b z (1:X)) (s y x)) (e22261 x y z u) (e22262 (b u (1:X)) (b z (1:X)) (s y x)))
theorem e22264 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (a (b (b x y) (1:X)) z u) (b y (1:X))) = (a (b u (1:X)) (b z (1:X)) (s y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b y (1:X)))) (e22200 (b x y) z u))) (e22263 x y z u))
theorem e22265 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (a (b x y) z u) (b x (1:X))) = (a (b u (1:X)) (b z (1:X)) (s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b x (1:X)))) (e22240 y x z u))) (e22264 y x z u))
theorem e22266 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (b x (1:X)) (b y (1:X)) (s z u)) = (a (b z u) y (T x (b z (1:X)))) :=
  (Eq.symm (e21488 (b z u) y x (b z (1:X)) (a (b x (1:X)) (b y (1:X)) (s z u)) (e22265 z u y x)))
theorem e22267 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (b x (1:X)) (b y (1:X)) (s z u)) = (a (s u z) y x) :=
  (Eq.symm (e12439 (a (s u z) y x) (a (b z u) y (T x (b z (1:X)))) (a (b x (1:X)) (b y (1:X)) (s z u)) (Eq.symm (e22205 z u y x)) (e22266 x y z u)))
theorem e22268 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (b (s x y) (1:X)) z u) = (a (s y x) z u) :=
  (e12526 (a (b (s x y) (1:X)) z u) (a (b u (1:X)) (b z (1:X)) (s x y)) (a (s y x) z u) (Eq.symm (e22204 u z (s x y))) (e22267 u z x y))
theorem e22269 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*((b (s z u) (1:X))*w))) = (T x (y*((b (b u z) (1:X))*w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*(j*w)))) (e19171 u z))) (e22199 x y (b (b u z) (1:X)) (b u (1:X)) w))
theorem e22270 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((a (b (s y z) (1:X)) u w)*((b (b z y) (1:X))*(u*w)))) = (T x (((b (s y z) (1:X))*u)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e13598 (b (s y z) (1:X)) u w))) (e22269 x (a (b (s y z) (1:X)) u w) y z (u*w))))
theorem e22271 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((a (b (s y z) (1:X)) u w)*((b (b z y) (1:X))*(u*w)))) = (T x (w*((b (s y z) (1:X))*u))) :=
  (Eq.symm (e12439 (T x (w*((b (s y z) (1:X))*u))) (T x (((b (s y z) (1:X))*u)*w)) (T x ((a (b (s y z) (1:X)) u w)*((b (b z y) (1:X))*(u*w)))) (e21039 x w ((b (s y z) (1:X))*u)) (e22270 x y z u w)))
theorem e22272 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((a (b (s y z) (1:X)) u w)*((b (b z y) (1:X))*(u*w)))) = (T x (w*((b (b z y) (1:X))*u))) :=
  (Eq.symm (e12439 (T x (w*((b (b z y) (1:X))*u))) (T x (w*((b (s y z) (1:X))*u))) (T x ((a (b (s y z) (1:X)) u w)*((b (b z y) (1:X))*(u*w)))) (Eq.symm (e22269 x w y z u)) (e22271 x y z u w)))
theorem e22273 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((a (b (s y z) (1:X)) u w)*(b (b z y) (u*w)))) = (T x (w*((b (b z y) (1:X))*u))) :=
  (Eq.symm (e12526 (T x (w*((b (b z y) (1:X))*u))) (T x ((a (b (s y z) (1:X)) u w)*((b (b z y) (1:X))*(u*w)))) (T x ((a (b (s y z) (1:X)) u w)*(b (b z y) (u*w)))) (Eq.symm (e22272 x y z u w)) (e22128 x (a (b (s y z) (1:X)) u w) (b z y) (u*w))))
theorem e22274 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((b (b y z) (u*w))*(a (b (s z y) (1:X)) u w))) = (T x (w*((b (b y z) (1:X))*u))) :=
  (e22119 x (a (b (s z y) (1:X)) u w) (b (b y z) (u*w)) (T x (w*((b (b y z) (1:X))*u))) (e22273 x z y u w))
theorem e22275 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((b (b y z) (u*w))*(a (b (s z y) (1:X)) u w))) = (T x (w*(b (b y z) u))) :=
  (Eq.symm (e12439 (T x (w*(b (b y z) u))) (T x (w*((b (b y z) (1:X))*u))) (T x ((b (b y z) (u*w))*(a (b (s z y) (1:X)) u w))) (Eq.symm (e22128 x w (b y z) u)) (e22274 x y z u w)))
theorem e22276 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((b (b y z) (u*w))*(a (s y z) u w))) = (T x (w*(b (b y z) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((b (b y z) (u*w))*j))) (e22268 z y u w))) (e22275 x y z u w))
theorem e22277 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x ((a (s y z) u w)*(b (b y z) (u*w)))) = (T x (w*(b (b y z) u))) :=
  (e22119 x (b (b y z) (u*w)) (a (s y z) u w) (T x (w*(b (b y z) u))) (e22276 x y z u w))
theorem e22278 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (b (b y (1:X)) z)) = (T x (z*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (z*j))) (e165 (1:X) y))) (e21047 x z (b y (1:X)))))
theorem e22279 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b (L y (b z (1:X)) (b u (1:X))) w)) = (T x (w*(R (b y (1:X)) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b j w))) (Eq.symm (e13123 y z u)))) (e22278 x (R (b y (1:X)) z u) w))
theorem e22280 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b (L y (b z (1:X)) (b u (1:X))) w)) = (T x (w*(L (b y (1:X)) z u))) :=
  (Eq.trans (e22279 x y z u w) (congrArg (fun j : X => (T x (w*j))) (e21171 (b y (1:X)) z u)))
theorem e22281 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(b (s z u) w))) = (T x (y*(b (b u z) w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*(b j w)))) (e43 z u))) (e21033 x y (s z u) u w)))
theorem e22282 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x ((a (b (s y z) (1:X)) u w)*(b (b z y) v5))) = (T x (b (L (s y z) (b u (1:X)) (b w (1:X))) v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e22201 (s y z) u w v5)))) (e22281 x (a (b (s y z) (1:X)) u w) y z v5)))
theorem e22283 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x ((a (b (s y z) (1:X)) u w)*(b (b z y) v5))) = (T x (v5*(L (b (s y z) (1:X)) u w))) :=
  (Eq.symm (e12439 (T x (v5*(L (b (s y z) (1:X)) u w))) (T x (b (L (s y z) (b u (1:X)) (b w (1:X))) v5)) (T x ((a (b (s y z) (1:X)) u w)*(b (b z y) v5))) (Eq.symm (e22280 x (s y z) u w v5)) (e22282 x y z u w v5)))
theorem e22284 [Identities X] [FlexibleAll X] (x y z u : X) : ((b (b x y) (1:X))*(b x (y*(L (b y x) z u)))) = (L (b (b x y) (1:X)) z u) :=
  (e21070 (b x (y*(L (b y x) z u))) ((b x y)*(L (b (b x y) (1:X)) z u)) (b (b x y) (1:X)) (L (b (b x y) (1:X)) z u) (Eq.symm (e220 x y z u)) (e12872 (b x y) z u))
theorem e22285 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*(z*(T u w)))) = v5 → (T x (y*(z*u))) = v5 :=
  fun h1 => (e22139 x (y*(z*u)) (L u z y) w v5 (Eq.trans (congrArg (fun j : X => (T x j)) (e14272 y z u w)) h1))
theorem e22286 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*(z*(s u w)))) = v5 → (T x (y*(z*(b w u)))) = v5 :=
  fun h1 => (e22285 x y z (b w u) (b w (1:X)) v5 (Eq.trans (congrArg (fun j : X => (T x (y*(z*j)))) (e12803 w u)) h1))
theorem e22287 [Identities X] (x y z : X) : ((x*(L (b x (1:X)) y z))*(b x (1:X))) = (L (b x (1:X)) y z) :=
  (e21071 (x*(L (b x (1:X)) y z)) ((s (1:X) (b x (1:X)))*(L (b x (1:X)) y z)) (L (b x (1:X)) y z) (b x (1:X)) (Eq.symm (e569 (1:X) x (L (b x (1:X)) y z))) (Eq.symm (e173 (b x (1:X)) y z)))
theorem e22288 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*((b (b z u) (1:X))*(T ((s u z)*(L (b (s u z) (1:X)) w v5)) (1:X))))) = (T x (y*(((s u z)*(L (b (s u z) (1:X)) w v5))*(b (s u z) (1:X))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e17845 (s u z) (1:X) w v5))) (e22269 x y u z (T ((s u z)*(L (b (s u z) (1:X)) w v5)) (1:X)))))
theorem e22289 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*((b (b z u) (1:X))*(T ((s u z)*(L (b (s u z) (1:X)) w v5)) (1:X))))) = (T x (y*(L (b (s u z) (1:X)) w v5))) :=
  (Eq.trans (e22288 x y z u w v5) (congrArg (fun j : X => (T x (y*j))) (e22287 (s u z) w v5)))
theorem e22290 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*((b (b z u) (1:X))*(T (s (u*(L (b u z) w v5)) z) (1:X))))) = (T x (y*(L (b (s u z) (1:X)) w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*((b (b z u) (1:X))*(T j (1:X)))))) (e1426 u z w v5))) (e22289 x y z u w v5))
theorem e22291 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*((b (b z u) (1:X))*(s (u*(L (b u z) w v5)) z)))) = (T x (y*(L (b (s u z) (1:X)) w v5))) :=
  (e22285 x y (b (b z u) (1:X)) (s (u*(L (b u z) w v5)) z) (1:X) (T x (y*(L (b (s u z) (1:X)) w v5))) (e22290 x y z u w v5))
theorem e22292 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*((b (b z u) (1:X))*(b z (u*(L (b u z) w v5)))))) = (T x (y*(L (b (s u z) (1:X)) w v5))) :=
  (e22286 x y (b (b z u) (1:X)) (u*(L (b u z) w v5)) z (T x (y*(L (b (s u z) (1:X)) w v5))) (e22291 x y z u w v5))
theorem e22293 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*(L (b (s z u) (1:X)) w v5))) = (T x (y*(L (b (b u z) (1:X)) w v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e22284 u z w v5))) (e22292 x y u z w v5)))
theorem e22294 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b (b x y) (1:X)) z u) = ((b (b x y) (1:X))*w) → (b x (y*(L (b y x) z u))) = w :=
  fun h1 => (e24 (b (b x y) (1:X)) (b x (y*(L (b y x) z u))) w (Eq.trans (e22284 x y z u) h1))
theorem e22295 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b x (y*(L (b y x) z u))) = (a (b (b x y) (1:X)) z u) :=
  (e22294 x y z u (a (b (b x y) (1:X)) z u) (e21746 (b (b x y) (1:X)) z u))
theorem e22296 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x ((b y z)*(((b z y)*(L (b (b z y) (1:X)) u w))*v5))) = (T x (v5*(L (b v5 (b (b z y) v5)) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((b y z)*j))) (e646 (b z y) v5 u w))) (e21093 x y z (v5*(L (b v5 (b (b z y) v5)) u w))))
theorem e22297 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x ((b y z)*((b z (y*(L (b y z) u w)))*v5))) = (T x (v5*(L (b v5 (b (b z y) v5)) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x ((b y z)*(j*v5)))) (e220 z y u w))) (e22296 x y z u w v5))
theorem e22298 [Identities X] [FlexibleAll X] (x y : X) : (b (x*y) (s (x*y) x)) = (b y (s y x)) :=
  (Eq.symm (e12439 (b y (s y x)) (L (b x (1:X)) x y) (b (x*y) (s (x*y) x)) (Eq.symm (e12728 x y)) (e4678 x y)))
theorem e22299 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b (x*y) (s (x*y) x)) z) (b (x*y) y) (x*y)) = (b (s (x*y) x) ((x*y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (b (x*y) (s (x*y) x)) z) (b (x*y) j) (x*y))) (e9 x y))) (e13249 (x*y) x z))
theorem e22300 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b x (s x y)) z) (b (y*x) x) (y*x)) = (b (s (y*x) y) ((y*x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j z) (b (y*x) x) (y*x))) (e22298 y x))) (e22299 y x z))
theorem e22301 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b x (s x y)) z) (b x (b y x)) (y*x)) = (b (s (y*x) y) ((y*x)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b (b x (s x y)) z) j (y*x))) (e12765 y x))) (e22300 x y z))
theorem e22302 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b x (s x y)) z) (b x (b y x)) (y*x)) = (b x ((x*y)*z)) :=
  (Eq.symm (e12439 (b x ((x*y)*z)) (b (s (y*x) y) ((y*x)*z)) (L (b (b x (s x y)) z) (b x (b y x)) (y*x)) (Eq.symm (e16769 y x z)) (e22301 x y z)))
theorem e22303 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (L y z (K u w))) = (b (s (K y x) x) (1:X)) :=
  (Eq.trans (e3465 x (L y z (K u w))) (congrArg (fun j : X => (b (s j x) (1:X))) (e15873 y z u w x)))
theorem e22304 [Identities X] (x y z : X) : (b (s (K x y) y) (1:X)) = z → (T y x) = z :=
  fun h1 => (Eq.symm (e12497 (1:X) (T y x) z (Eq.trans (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e3464 x y))) h1)))
theorem e22305 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (L y z (K u w))) = v5 → (T x y) = v5 :=
  fun h1 => (e22304 y x v5 (Eq.trans (Eq.symm (e22303 x y z u w)) h1))
theorem e22306 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (T x (L y z (T u w))) = v5 → (T x (L y z u)) = v5 :=
  fun h1 => (e22305 x (L y z u) (u*z) u w v5 (Eq.trans (congrArg (fun j : X => (T x j)) (e14480 y z u w)) h1))
theorem e22307 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L y z (b z u))) = (x*(K x (L y z u))) :=
  (Eq.symm (e21070 (K x (L y z u)) (K x (L y z (b z u))) x (T x (L y z (b z u))) (Eq.symm (e18375 x y z u)) (e22096 x (L y z (b z u)))))
theorem e22308 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L y z (b z u))) = (T x (L y z u)) :=
  (Eq.symm (e12439 (T x (L y z u)) (x*(K x (L y z u))) (T x (L y z (b z u))) (e2349 x (L y z u)) (e22307 x y z u)))
theorem e22309 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L (b (b y (s y z)) u) (b y (b z y)) (b (b y (b z y)) y))) = (T x (b (s y z) (y*u))) :=
  (Eq.trans (e22308 x (b (b y (s y z)) u) (b y (b z y)) y) (congrArg (fun j : X => (T x j)) (e13249 y z u)))
theorem e22310 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L (b (b y (s y z)) u) (b y (b z y)) ((b (b z y) y)*y))) = (T x (b (s y z) (y*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L (b (b y (s y z)) u) (b y (b z y)) j))) (e17289 y (b z y)))) (e22309 x y z u))
theorem e22311 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L (b (b y (s y z)) u) (b y (b z y)) ((T z y)*y))) = (T x (b (s y z) (y*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L (b (b y (s y z)) u) (b y (b z y)) (j*y)))) (Eq.symm (e12460 z y)))) (e22310 x y z u))
theorem e22312 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L (b (b y (s y z)) u) (b y (b z y)) (T (z*y) y))) = (T x (b (s y z) (y*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L (b (b y (s y z)) u) (b y (b z y)) j))) (Eq.symm (e12921 z y)))) (e22311 x y z u))
theorem e22313 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (L (b (b y (s y z)) u) (b y (b z y)) (z*y))) = (T x (b (s y z) (y*u))) :=
  (e22306 x (b (b y (s y z)) u) (b y (b z y)) (z*y) y (T x (b (s y z) (y*u))) (e22312 x y z u))
theorem e22314 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (s y z) (y*u))) = (T x (b y ((y*z)*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e22302 y z u))) (e22313 x y z u)))
theorem e22315 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b y ((y*z)*u))) = (T x ((y*u)*(b y z))) :=
  (Eq.symm (e12526 (T x ((y*u)*(b y z))) (T x (b (s y z) (y*u))) (T x (b y ((y*z)*u))) (Eq.symm (e22141 x y z (y*u))) (e22314 x y z u)))
theorem e22316 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (s y (b z (b u y)))) = (T x (b (b z y) (u*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e21469 u y z))) (e21046 x (u*y) (b z y)))
theorem e22317 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b (b y z) (u*z))) = w → (T x (b (b y (b u z)) z)) = w :=
  fun h1 => (e21188 x z (b y (b u z)) w (Eq.trans (e22316 x z y u) h1))
theorem e22318 [Twice X] (x y z : X) : ((b (K x y) z)*(K x y)) = z :=
  (e13252 (K x y) ((b (K x y) z)*(K x y)) (T (b (K x y) z) (K x y)) z (Eq.symm (e13 (b (K x y) z) (K x y))) (Eq.symm (e21014 (b (K x y) z) x y)))
theorem e22319 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x y) = z → (T x (b (K u w) y)) = z :=
  fun h1 => (e22139 x (b (K u w) y) u w z (Eq.trans (congrArg (fun j : X => (T x j)) (e22318 u w y)) h1))
theorem e22320 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b y (z*u))) = (T x (b y (u*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b y j))) (e12464 u z))) (e22146 x y (u*z) u))
theorem e22321 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (b (K y z) (b u (w*v5)))) = (T x (b u (v5*w))) :=
  (e22319 x (b u (w*v5)) (T x (b u (v5*w))) y z (e22320 x u w v5))
theorem e22322 [Twice X] (x y z : X) : (K x (K y z)) = (1:X) :=
  (e0 x (K y z) (e21014 x y z))
theorem e22323 [Twice X] (x y z : X) : (T x (K y z)) = (b (1:X) x) :=
  (e12526 (T x (K y z)) x (b (1:X) x) (e21014 x y z) (Eq.symm (e10 x)))
theorem e22324 [Twice X] (x y z u w v5 : X) : (T x (K y z)) = (b (K u (K w v5)) x) :=
  (Eq.trans (e22323 x y z) (congrArg (fun j : X => (b j x)) (Eq.symm (e22322 u w v5))))
theorem e22325 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (b (K y (K z u)) w)) = v5 → (T x w) = v5 :=
  fun h1 => (e21044 x w (K (1:X) (1:X)) v5 (Eq.trans (congrArg (fun j : X => (T x j)) (e22324 w (1:X) (1:X) y z u)) h1))
theorem e22326 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b y (z*u))) = w → (T x (b y (u*z))) = w :=
  fun h1 => (e22325 x (1:X) (1:X) (1:X) (b y (u*z)) w (Eq.trans (e22321 x (1:X) (K (1:X) (1:X)) y u z) h1))
theorem e22327 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(b (s y x) z)) = (b (b x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (s y x) z))) (e12514 x y))) (e3488 x y z))
theorem e22328 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((b (b x y) z)*(K y x)) = (b (s y x) z) :=
  (e21107 x y (b (s y x) z) (b (b x y) z) (e22327 x y z))
theorem e22329 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (b (s y z) u)) = w → (T x (b (b z y) u)) = w :=
  fun h1 => (e22139 x (b (b z y) u) y z w (Eq.trans (congrArg (fun j : X => (T x j)) (e22328 z y u)) h1))
theorem e22330 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (b y z) (z*u))) = (T x (b z ((z*y)*u))) :=
  (e22329 x z y (z*u) (T x (b z ((z*y)*u))) (e22314 x z y u))
theorem e22331 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (b y z) (u*z))) = (T x (b z ((z*y)*u))) :=
  (e22326 x (b y z) z u (T x (b z ((z*y)*u))) (e22330 x y z u))
theorem e22332 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (b y (b z u)) u)) = (T x (b u ((u*y)*z))) :=
  (e22317 x y u z (T x (b u ((u*y)*z))) (e22331 x y u z))

end AimBound.Cert
