import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq037

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is uflex_to_mbol@1:1462. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e20778 [Identities X] [FlexibleAll X] (x y z u w : X) : (s (R x y z) (a x u w)) = (b (a x u w) (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (R j y z) (a x u w))) (e17158 x u w))) (e20777 x (a x u w) y z))
theorem e20779 [Identities X] [FlexibleAll X] (x y z : X) : (s (b x ((x*y)*z)) z) = (y*(a x y z)) :=
  (Eq.symm (e12642 y (s (b x ((x*y)*z)) z) (a x y z) (Eq.symm (e13211 x y z))))
theorem e20780 [Identities X] [FlexibleAll X] (x y z : X) : (s (b (x*y) ((x*y)*(R z x y))) (a z x y)) = (z*(a (x*y) z (a z x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (b (x*y) j) (a z x y))) (e10908 x y z))) (e20779 (x*y) z (a z x y)))
theorem e20781 [Identities X] [FlexibleAll X] (x y z : X) : (x*(a (y*z) x (a x y z))) = (s (R x y z) (a x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (a x y z))) (e9 (y*z) (R x y z)))) (e20780 y z x)))
theorem e20782 [Identities X] [FlexibleAll X] (x y z : X) : (x*(a (y*z) x (a x y z))) = (b (a x y z) (R x y z)) :=
  (Eq.symm (e12439 (b (a x y z) (R x y z)) (s (R x y z) (a x y z)) (x*(a (y*z) x (a x y z))) (Eq.symm (e20778 x y z y z)) (e20781 x y z)))
theorem e20783 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x (b x (L x y z)) u) (R x (b x (L x y z)) u)) = (x*(1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e20776 x y z u x))) (e20782 x (b x (L x y z)) u)))
theorem e20784 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x (b x (L x y z)) u) (R x (b x (L x y z)) u)) = x :=
  (Eq.symm (e12439 x (x*(1:X)) (b (a x (b x (L x y z)) u) (R x (b x (L x y z)) u)) (Eq.symm (e11 x)) (e20783 x y z u)))
theorem e20785 [Identities X] (x y z u w : X) : (b ((a x y z)*(x*u)) ((x*(a x y z))*u)) = w → (a (a x y z) x u) = w :=
  fun h1 => (e13324 (a x y z) x u w (Eq.trans (congrArg (fun j : X => (b ((a x y z)*(x*u)) (j*u))) (e8514 x y z)) h1))
theorem e20786 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((x*(a x y z))*(L u x (a x y z))) ((x*(a x y z))*u)) = (s (u*(x*(a x y z))) ((u*x)*(a x y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (u*(x*(a x y z))) j)) (e20369 u x y z))) (e18037 u (x*(a x y z)) x (a x y z))))
theorem e20787 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((x*(a x y z))*(L u x (a x y z))) ((x*(a x y z))*u)) = (b (u*x) (s (u*(x*(a x y z))) (a x y z))) :=
  (Eq.symm (e12439 (b (u*x) (s (u*(x*(a x y z))) (a x y z))) (s (u*(x*(a x y z))) ((u*x)*(a x y z))) (b ((x*(a x y z))*(L u x (a x y z))) ((x*(a x y z))*u)) (Eq.symm (e17384 u x (a x y z))) (e20786 x y z u)))
theorem e20788 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((a x y z)*((T x (a x y z))*u)) ((x*(a x y z))*u)) = (b (u*x) (s (u*(x*(a x y z))) (a x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*(a x y z))*u))) (e6363 x (a x y z) u))) (e20787 x y z u))
theorem e20789 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((a x y z)*(x*u)) ((x*(a x y z))*u)) = (b (u*x) (s (u*(x*(a x y z))) (a x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((a x y z)*(j*u)) ((x*(a x y z))*u))) (e17158 x y z))) (e20788 x y z u))
theorem e20790 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) (s (x*(y*(a y z u))) (a y z u))) = (a (a y z u) y x) :=
  (Eq.symm (e20785 y z u x (b (x*y) (s (x*(y*(a y z u))) (a y z u))) (e20789 y z u x)))
theorem e20791 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*y) (s (x*(y*(a y z u))) (a y z u))) = (a y (a y z u) x) :=
  (Eq.symm (e12439 (a y (a y z u) x) (a (a y z u) y x) (b (x*y) (s (x*(y*(a y z u))) (a y z u))) (Eq.symm (e19374 y z u x)) (e20790 x y z u)))
theorem e20792 [Identities X] [FlexibleAll X] (x y z : X) : (x*(b (y*x) (s (y*(x*z)) z))) = (b (a y x z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e17987 z x y))) (e19741 x z y))
theorem e20793 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x y (a y z u)) y) = (y*(a y (a y z u) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e20791 x y z u))) (e20792 y x (a y z u))))
theorem e20794 [Identities X] [FlexibleAll X] (x y z : X) : (s x (a y x z)) = (b (a y x z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e17130 y x z))) (e12756 x (a y x z)))
theorem e20795 [Identities X] [FlexibleAll X] (x y z : X) : (s x ((a y x z)*x)) = (b x (b (a y x z) x)) :=
  (Eq.trans (e12881 x (a y x z)) (congrArg (fun j : X => (b x j)) (e20794 x y z)))
theorem e20796 [Identities X] [FlexibleAll X] (x y z : X) : (s x (x*(a y x z))) = (b x (b (a y x z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e17131 y x z))) (e20795 x y z))
theorem e20797 [Identities X] [FlexibleAll X] (x y z : X) : (b x (b (a (y*z) x (a x y z)) x)) = (s x (b (a x y z) (R x y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e20782 x y z))) (e20796 x (y*z) (a x y z))))
theorem e20798 [Identities X] [FlexibleAll X] (x y z : X) : (b x (x*(a x (a x y z) (y*z)))) = (s x (b (a x y z) (R x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e20793 (y*z) x y z))) (e20797 x y z))
theorem e20799 [Identities X] [FlexibleAll X] (x y z : X) : (s x (b (a x y z) (R x y z))) = (a x (a x y z) (y*z)) :=
  (Eq.symm (e12442 x (a x (a x y z) (y*z)) (s x (b (a x y z) (R x y z))) (e20798 x y z)))
theorem e20800 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (a x (b x (L x y z)) u) ((b x (L x y z))*u)) = (s x x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e20784 x y z u))) (e20799 x (b x (L x y z)) u)))
theorem e20801 [Identities X] [FlexibleAll X] (x y z u : X) : (a x (a x (b x (L x y z)) u) ((b x (L x y z))*u)) = (1:X) :=
  (Eq.symm (e12439 (1:X) (s x x) (a x (a x (b x (L x y z)) u) ((b x (L x y z))*u)) (Eq.symm (e299 x)) (e20800 x y z u)))
theorem e20802 [Identities X] [FlexibleAll X] (x y z u : X) : ((1:X)*(R x (b x (L x y z)) u)) = (x*(a x (b x (L x y z)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R x (b x (L x y z)) u))) (e20801 x y z u))) (e19413 x (b x (L x y z)) u))
theorem e20803 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a x (b x (L x y z)) u)) = (R x (b x (L x y z)) u) :=
  (Eq.symm (e4773 (R x (b x (L x y z)) u) (x*(a x (b x (L x y z)) u)) (e20802 x y z u)))
theorem e20804 [Identities X] [FlexibleAll X] (x y z u : X) : (R x (b x (L x y z)) u) = (x*(a (a x x u) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e20772 x y z u))) (e20803 x y z u)))
theorem e20805 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (y*(R x z u))) = ((b x y)*(R x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(R x z u)))) (e12660 x (b x y) z u))) (e3411 x y (R x z u)))
theorem e20806 [Identities X] [FlexibleAll X] (x y z : X) : (L x (a y y z) y) = x :=
  (e265 y (a y y z) x (e19354 y z x))
theorem e20807 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (a (a y y z) u w) y) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j y)) (e20500 y z u w))) (e20806 x y (b z (L z u w))))
theorem e20808 [Identities X] [FlexibleAll X] (x y z u w : X) : (b x ((L y (a (a x x z) u w) x)*(R x (b x (L x u w)) z))) = ((a (a x x z) u w)*(T y (x*(a (a x x z) u w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((L y (a (a x x z) u w) x)*j))) (Eq.symm (e20804 x u w z)))) (e2649 x y (a (a x x z) u w)))
theorem e20809 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a (a x x y) z u)*(T w (x*(a (a x x y) z u)))) = (b x (w*(R x (b x (L x z u)) y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (j*(R x (b x (L x z u)) y)))) (e20807 w x y z u))) (e20808 x w y z u)))
theorem e20810 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a (a x x y) z u)*(T w (x*(a (a x x y) z u)))) = ((b x w)*(R x (b x (L x z u)) y)) :=
  (Eq.symm (e12439 ((b x w)*(R x (b x (L x z u)) y)) (b x (w*(R x (b x (L x z u)) y))) ((a (a x x y) z u)*(T w (x*(a (a x x y) z u)))) (Eq.symm (e20805 x w (b x (L x z u)) y)) (e20809 x y z u w)))
theorem e20811 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a (a x x y) z u)*(T w (R x (b x (L x z u)) y))) = ((b x w)*(R x (b x (L x z u)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a (a x x y) z u)*(T w j))) (Eq.symm (e20804 x z u y)))) (e20810 x y z u w))
theorem e20812 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a (a x x y) z u)*(T w (L x (b x (L x z u)) y))) = ((b x w)*(R x (b x (L x z u)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a (a x x y) z u)*j)) (e10247 w x (b x (L x z u)) y))) (e20811 x y z u w))
theorem e20813 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a (a x x y) z u)*(T w (L x (L x z u) y))) = ((b x w)*(R x (b x (L x z u)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a (a x x y) z u)*j)) (e20769 w x (L x z u) y))) (e20812 x y z u w))
theorem e20814 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a (a x x y) z u)*(T w (L x x (L y z u)))) = ((b x w)*(R x (b x (L x z u)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a (a x x y) z u)*j)) (e20767 w x x z u y))) (e20813 x y z u w))
theorem e20815 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b x y)*(R x (b x (L x z u)) w)) = ((a (a x x w) z u)*(T y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((a (a x x w) z u)*j)) (e18050 y x (L w z u)))) (e20814 x w z u y)))
theorem e20816 [Identities X] [FlexibleAll X] (x y z u w : X) : ((b x y)*(R x (b x (L x z u)) w)) = (T ((a (a x x w) z u)*y) x) :=
  (Eq.symm (e12439 (T ((a (a x x w) z u)*y) x) ((a (a x x w) z u)*(T y x)) ((b x y)*(R x (b x (L x z u)) w)) (e20765 x w z u y x) (e20815 x y z u w)))
theorem e20817 [Identities X] [FlexibleAll X] (x y z u w : X) : ((R x (b x (L x y z)) u)*(L w (a (a x x u) y z) x)) = (x*((a (a x x u) y z)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L w (a (a x x u) y z) x))) (Eq.symm (e20804 x y z u)))) (e37 x (a (a x x u) y z) w))
theorem e20818 [Identities X] [FlexibleAll X] (x y z u w : X) : ((R x (b x (L x y z)) u)*w) = (x*((a (a x x u) y z)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((R x (b x (L x y z)) u)*j)) (e20807 w x u y z))) (e20817 x y z u w))
theorem e20819 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (b x (L x y z)) x)*(R x (b x (L x y z)) u)) = (x*((a (a x x u) y z)*(b x (b x (L x y z))))) :=
  (e12526 ((s (b x (L x y z)) x)*(R x (b x (L x y z)) u)) ((R x (b x (L x y z)) u)*(b x (b x (L x y z)))) (x*((a (a x x u) y z)*(b x (b x (L x y z))))) (Eq.symm (e17371 x (b x (L x y z)) u)) (e20818 x y z u (b x (b x (L x y z)))))
theorem e20820 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (x*((a (a y y z) u w)*((a (a z y y) u w)*(b x v5)))) = v5 :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((a (a y y z) u w)*j))) (e20284 y z u w (b x v5)))) (e211 x (a (a y y z) u w) v5))
theorem e20821 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (R x (b x (L x y z)) u) (x*((a (a x x u) y z)*w))) = (L w (a (a x x u) y z) x) :=
  (Eq.symm (Eq.trans (e30 w (a (a x x u) y z) x) (congrArg (fun j : X => (b j (x*((a (a x x u) y z)*w)))) (Eq.symm (e20804 x y z u)))))
theorem e20822 [Identities X] [FlexibleAll X] (x y z u w : X) : (L ((a (a x y y) z u)*(b y w)) (a (a y y x) z u) y) = (b (R y (b y (L y z u)) x) w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R y (b y (L y z u)) x) j)) (e20820 y y x z u w))) (e20821 y z u x ((a (a x y y) z u)*(b y w)))))
theorem e20823 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x (a (a y y z) u w) y) = v5 → x = v5 :=
  fun h1 => (e12492 x (a (a y y z) u w) y v5 (Eq.trans h1 (Eq.symm (e20807 v5 y z u w))))
theorem e20824 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (R x (b x (L x y z)) u) w) = v5 → ((a (a u x x) y z)*(b x w)) = v5 :=
  fun h1 => (e20823 ((a (a u x x) y z)*(b x w)) x u y z v5 (Eq.trans (e20822 u x y z w) h1))
theorem e20825 [Identities X] [FlexibleAll X] (x y z u : X) : (a (a x y z) u x) = (1:X) :=
  (Eq.symm (e12426 ((a x y z)*(u*x)) (((a x y z)*u)*x) (a (a x y z) u x) (Eq.symm (e18779 x y z u)) (e4587 (a x y z) u x)))
theorem e20826 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (a (a x x y) z u) w x) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j w x)) (e20500 x y z u))) (e20825 x x (b y (L y z u)) w))
theorem e20827 [Identities X] [FlexibleAll X] (x y z u : X) : (b (b x (1:X)) (a (a x x y) z u)) = (x*(a (a x x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b x j) (a (a x x y) z u))) (e20826 x y z u x))) (e18850 x (a (a x x y) z u)))
theorem e20828 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(L (a (a y y z) u w) y x)) = (x*(b (b y (1:X)) (a (a y y z) u w))) :=
  (Eq.trans (e37 x y (a (a y y z) u w)) (congrArg (fun j : X => (x*j)) (Eq.symm (e20827 y z u w))))
theorem e20829 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a (a y y (L z y x)) u w)) = (x*(b (b y (1:X)) (a (a y y z) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e20184 y z y x u w)))) (e20828 x y z u w))
theorem e20830 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(b (b y (1:X)) (a (a y y z) u w))) = ((x*y)*(a (a y y z) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*(a j u w))) (e19148 y z x))) (e20829 x y z u w)))
theorem e20831 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a (a y y z) u w)) = (x*(y*(a (a y y z) u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e20827 y z u w))) (e20830 x y z u w)))
theorem e20832 [Identities X] [FlexibleAll X] (x y z u w : X) : (R x y (a (a y y z) u w)) = x :=
  (e830 x y (a (a y y z) u w) x (e20831 x y z u w))
theorem e20833 [Identities X] [FlexibleAll X] (x y z u w : X) : (R (T (s x y) (R y (b y (L y z u)) w)) y (a (a y y w) z u)) = (b (y*(a (a y y w) z u)) (x*(a (a y y w) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (T (s x y) j) y (a (a y y w) z u))) (Eq.symm (e20804 y z u w)))) (e8599 x y (a (a y y w) z u)))
theorem e20834 [Identities X] [FlexibleAll X] (x y z u w : X) : (R (T (s x y) (L y (b y (L y z u)) w)) y (a (a y y w) z u)) = (b (y*(a (a y y w) z u)) (x*(a (a y y w) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y (a (a y y w) z u))) (e10247 (s x y) y (b y (L y z u)) w))) (e20833 x y z u w))
theorem e20835 [Identities X] [FlexibleAll X] (x y z u w : X) : (R (T (s x y) (L y (L y z u) w)) y (a (a y y w) z u)) = (b (y*(a (a y y w) z u)) (x*(a (a y y w) z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y (a (a y y w) z u))) (e20769 (s x y) y (L y z u) w))) (e20834 x y z u w))
theorem e20836 [Identities X] [FlexibleAll X] (x y z u w : X) : (R (T (s x y) (L y y (L z u w))) y (a (a y y z) u w)) = (b (y*(a (a y y z) u w)) (x*(a (a y y z) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y (a (a y y z) u w))) (e20767 (s x y) y y u w z))) (e20835 x y u w z))
theorem e20837 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (x*(a (a x x y) z u)) (w*(a (a x x y) z u))) = (R (T (s w x) x) x (a (a x x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j x (a (a x x y) z u))) (e18050 (s w x) x (L y z u)))) (e20836 w x y z u)))
theorem e20838 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (x*(a (a x x y) z u)) (w*(a (a x x y) z u))) = (R (b x w) x (a (a x x y) z u)) :=
  (Eq.trans (e20837 x y z u w) (congrArg (fun j : X => (R j x (a (a x x y) z u))) (e43 w x)))
theorem e20839 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (x*(a (a x x y) z u)) (w*(a (a x x y) z u))) = (b x w) :=
  (Eq.symm (e12439 (b x w) (R (b x w) x (a (a x x y) z u)) (b (x*(a (a x x y) z u)) (w*(a (a x x y) z u))) (Eq.symm (e20832 (b x w) x y z u)) (e20838 x y z u w)))
theorem e20840 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (R x (b x (L x y z)) u) (w*(a (a x x u) y z))) = (b x w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (w*(a (a x x u) y z)))) (Eq.symm (e20804 x y z u)))) (e20839 x u y z w))
theorem e20841 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a (a x y y) z u)*(b y (w*(a (a y y x) z u)))) = (b y w) :=
  (e20824 y z u x (w*(a (a y y x) z u)) (b y w) (e20840 y z u x w))
theorem e20842 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*((a (a x x y) z u)*(b x w))) = (w*(a (a x x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*((a (a x x y) z u)*j))) (e20841 y x z u w))) (e20820 x x y z u (w*(a (a x x y) z u))))
theorem e20843 [Identities X] [FlexibleAll X] (x y z u : X) : ((s (b x (L x y z)) x)*(R x (b x (L x y z)) u)) = ((b x (L x y z))*(a (a x x u) y z)) :=
  (e12526 ((s (b x (L x y z)) x)*(R x (b x (L x y z)) u)) (x*((a (a x x u) y z)*(b x (b x (L x y z))))) ((b x (L x y z))*(a (a x x u) y z)) (e20819 x y z u) (e20842 x u y z (b x (L x y z))))
theorem e20844 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (s (L x y z) x))*(R x (b x (L x y z)) u)) = ((b x (L x y z))*(a (a x x u) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R x (b x (L x y z)) u))) (e12876 x (L x y z)))) (e20843 x y z u))
theorem e20845 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (b x (L x y z)))*(R x (b x (L x y z)) u)) = ((b x (L x y z))*(a (a x x u) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x j)*(R x (b x (L x y z)) u))) (e9021 x y z))) (e20844 x y z u))
theorem e20846 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((a (a x x y) z u)*(b x (L x z u))) x) = ((b x (L x z u))*(a (a x x y) z u)) :=
  (e12526 (T ((a (a x x y) z u)*(b x (L x z u))) x) ((b x (b x (L x z u)))*(R x (b x (L x z u)) y)) ((b x (L x z u))*(a (a x x y) z u)) (Eq.symm (e20816 x (b x (L x z u)) z u y)) (e20845 x z u y))
theorem e20847 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (L x y z))*(a (a x x u) y z)) = (T (L (b x (L x y z)) x u) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e20724 x u y z))) (e20846 x u y z)))
theorem e20848 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (L x y z))*(a (a x x u) y z)) = (L (T (b x (L x y z)) x) x u) :=
  (Eq.symm (e12439 (L (T (b x (L x y z)) x) x u) (T (L (b x (L x y z)) x u) x) ((b x (L x y z))*(a (a x x u) y z)) (e41 (b x (L x y z)) x x u) (e20847 x y z u)))
theorem e20849 [Identities X] [FlexibleAll X] (x y z u : X) : ((b x (L x y z))*(a (a x x u) y z)) = (L (b x (L x y z)) x u) :=
  (Eq.trans (e20848 x y z u) (congrArg (fun j : X => (L j x u)) (e8791 x y z)))
theorem e20850 [Identities X] [FlexibleAll X] (x y z u w : X) : (a (a x x (L y z u)) w u) = (a (a x x y) w u) :=
  (Eq.symm (e12439 (a (a x x y) w u) (L (a (a x x y) w u) z u) (a (a x x (L y z u)) w u) (Eq.symm (e19484 (a x x y) w u z)) (e20184 x y z u w u)))
theorem e20851 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b x (L x y z)) x (L u w z)) = ((b x (L x y z))*(a (a x x u) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L x y z))*j)) (e20850 x u w z y))) (e20849 x y z (L u w z))))
theorem e20852 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b x (L x y z)) x (L u w z)) = (L (b x (L x y z)) x u) :=
  (Eq.symm (e12439 (L (b x (L x y z)) x u) ((b x (L x y z))*(a (a x x u) y z)) (L (b x (L x y z)) x (L u w z)) (Eq.symm (e20849 x y z u)) (e20851 x y z u w)))
theorem e20853 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b (L x y z) x) x (L u w z)) = (b (L (b x (L x y z)) x u) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e20852 x y z u w))) (e17405 x y z (L u w z))))
theorem e20854 [Identities X] [FlexibleAll X] (x y z u w : X) : (L (b (L x y z) x) x (L u w z)) = (L (b (L x y z) x) x u) :=
  (Eq.symm (e12439 (L (b (L x y z) x) x u) (b (L (b x (L x y z)) x u) (1:X)) (L (b (L x y z) x) x (L u w z)) (Eq.symm (e17405 x y z u)) (e20853 x y z u w)))
theorem e20855 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (L (b (L z y x) z) z (x*y)) :=
  (e20559 z y x (L (b (L z y x) z) z (x*y)) (e20854 z y x (x*y) y))
theorem e20856 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (1:X)) (b y (1:X)) (b z (1:X))) = (a z y x) :=
  (e12439 (a (b x (1:X)) (b y (1:X)) (b z (1:X))) (L (b (L x y z) x) x (z*y)) (a z y x) (Eq.symm (e17406 x y z)) (e20855 z y x))
theorem e20857 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (L x y z) (1:X)) (b y (1:X)) (b z (1:X))) = u → (a z y x) = u :=
  fun h1 => (e17314 z y x y u (Eq.trans (Eq.symm (e19919 x y z)) h1))
theorem e20858 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (L z y x)) = (a x y z) :=
  (Eq.symm (e20857 z y x (a x y (L z y x)) (e20856 (L z y x) y x)))
theorem e20859 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (1:X)) (b y (1:X)) (b (R z y x) (1:X))) = (a (b x (1:X)) (b y (1:X)) (b z (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a (b x (1:X)) (b y (1:X)) j)) (e13124 z y x))) (e20858 (b x (1:X)) (b y (1:X)) (b z (1:X))))
theorem e20860 [Identities X] [FlexibleAll X] (x y z : X) : (a (R x y z) y z) = (a (b z (1:X)) (b y (1:X)) (b x (1:X))) :=
  (e12526 (a (R x y z) y z) (a (b z (1:X)) (b y (1:X)) (b (R x y z) (1:X))) (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (Eq.symm (e20856 z y (R x y z))) (e20859 z y x))
theorem e20861 [Identities X] [FlexibleAll X] (x y z : X) : (a (R x y z) y z) = (a x y z) :=
  (Eq.symm (e12439 (a x y z) (a (b z (1:X)) (b y (1:X)) (b x (1:X))) (a (R x y z) y z) (Eq.symm (e20856 z y x)) (e20860 x y z)))
theorem e20862 [Identities X] [FlexibleAll X] (x y z u : X) : ((T x y)*(z*(a (R x z u) z u))) = ((K x y)*((R x z u)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e19470 z x u))) (e17373 x y z u))
theorem e20863 [Identities X] [FlexibleAll X] (x y z u : X) : ((K x y)*((R x z u)*z)) = ((T x y)*(z*(a x z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(z*j))) (e20861 x z u))) (e20862 x y z u)))
theorem e20864 [Identities X] [FlexibleAll X] (x y z : X) : (L x y z) = (b ((z*y)*(a z y x)) ((z*y)*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((z*y)*x))) (e16956 z y x))) (e17887 (z*y) x y z)))
theorem e20865 [Identities X] [FlexibleAll X] (x y z : X) : (L x y z) = (b (z*(y*(a z y x))) ((z*y)*x)) :=
  (Eq.trans (e20864 x y z) (congrArg (fun j : X => (b j ((z*y)*x))) (e13155 z y y x)))
theorem e20866 [Identities X] [FlexibleAll X] (x y z : X) : (L x y z) = (b ((T z y)*(y*(a (T z y) y x))) (((T z y)*y)*x)) :=
  (e12526 (L x y z) (L x y (T z y)) (b ((T z y)*(y*(a (T z y) y x))) (((T z y)*y)*x)) (Eq.symm (e5149 x y z)) (e20865 x y (T z y)))
theorem e20867 [Identities X] [FlexibleAll X] (x y z : X) : (L x y z) = (b ((T z y)*(y*(a z y x))) (((T z y)*y)*x)) :=
  (Eq.trans (e20866 x y z) (congrArg (fun j : X => (b ((T z y)*(y*j)) (((T z y)*y)*x))) (e14869 z y x)))
theorem e20868 [Identities X] [FlexibleAll X] (x y z : X) : (L x y z) = (b ((T z y)*(y*(a z y x))) ((T (z*y) y)*x)) :=
  (Eq.trans (e20867 x y z) (congrArg (fun j : X => (b ((T z y)*(y*(a z y x))) (j*x))) (Eq.symm (e12921 z y))))
theorem e20869 [Identities X] [FlexibleAll X] (x y z : X) : (L x y z) = (b ((K z y)*((R z y x)*y)) ((T (z*y) y)*x)) :=
  (Eq.trans (e20868 x y z) (congrArg (fun j : X => (b j ((T (z*y) y)*x))) (Eq.symm (e20863 z y y x))))
theorem e20870 [Identities X] [FlexibleAll X] (x y z : X) : (L x y z) = (b (T ((R z y x)*y) y) ((T (z*y) y)*x)) :=
  (Eq.trans (e20869 x y z) (congrArg (fun j : X => (b j ((T (z*y) y)*x))) (e17379 z y x)))
theorem e20871 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (R z y x)) = (L x y z) :=
  (e12439 (L x y (R z y x)) (b (T ((R z y x)*y) y) ((T (z*y) y)*x)) (L x y z) (Eq.symm (e16853 z y x)) (e20870 x y z))
theorem e20872 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (s (s z x) y)) = (L x y (s z (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e87 z x y))) (e20871 x y (s (s z x) y))))
theorem e20873 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (s (s z x) y)) = (L x y (b (y*x) z)) :=
  (Eq.symm (e12439 (L x y (b (y*x) z)) (L x y (s z (y*x))) (L x y (s (s z x) y)) (Eq.symm (e16848 x y z)) (e20872 x y z)))
theorem e20874 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b (y*x) z)) = (L x y (b y (s z x))) :=
  (Eq.symm (e16846 x y (s z x) (L x y (b (y*x) z)) (e20873 x y z)))
theorem e20875 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b y (s z x))) = (b ((s z (y*x))*y) z) :=
  (Eq.symm (e12526 (b ((s z (y*x))*y) z) (L x y (b (y*x) z)) (L x y (b y (s z x))) (Eq.symm (e16844 x y z)) (e20874 x y z)))
theorem e20876 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b y (b x z))) = (b ((s z (y*x))*y) z) :=
  (e12526 (L x y (b y (b x z))) (L x y (b y (s z x))) (b ((s z (y*x))*y) z) (Eq.symm (e16843 x y y z)) (e20875 x y z))
theorem e20877 [Identities X] (x y z u w : X) : (L x y (R (s z x) u w)) = (L x y (R (b x z) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e133 z x u w))) (e15526 x y (R (s z x) u w))))
theorem e20878 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x y (R (T z y) u w)) = v5 → (L x y (R z u w)) = v5 :=
  fun h1 => (e20028 x y (R z u w) v5 (Eq.trans (congrArg (fun j : X => (L x y j)) (Eq.symm (e55 z y u w))) h1))
theorem e20879 [Identities X] (x y z u w : X) : (L x y (L (s z x) u w)) = (L x y (L (b x z) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e331 z x u w))) (e15526 x y (L (s z x) u w))))
theorem e20880 [Identities X] (x y z : X) : (b (x*y) ((y*(s z y))*x)) = (L (s (T z x) y) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e2041 y z x))) (e513 y (y*(s z y)) x)))
theorem e20881 [Identities X] (x y z : X) : ((s x (y*z))*(T y z)) = ((s x (z*y))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e6913 x y z))) (e2445 (s x (y*z)) y z)))
theorem e20882 [FlexibleAll X] (x y z : X) : (b (x*(T y z)) (x*(T (y*z) z))) = (L z (T y z) x) :=
  (Eq.symm (Eq.trans (e30 z (T y z) x) (congrArg (fun j : X => (b (x*(T y z)) (x*j))) (Eq.symm (e12921 y z)))))
theorem e20883 [Identities X] [FlexibleAll X] (x y z : X) : (b ((s x (y*z))*(T y z)) (x*(K (y*z) z))) = (L z (T y z) (s x (y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s x (y*z))*(T y z)) j)) (e2443 x (y*z) z))) (e20882 (s x (y*z)) y z))
theorem e20884 [Identities X] [FlexibleAll X] (x y z : X) : (b ((s x (y*z))*z) (x*(K (z*y) y))) = (L y (T z y) (s x (z*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(K (z*y) y)))) (e20881 x z y))) (e20883 x z y))
theorem e20885 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T y x) (s z (y*x))) = (b ((s z (x*y))*y) (z*(K y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s z (x*y))*y) (z*j))) (e16869 y x))) (e20884 z x y)))
theorem e20886 [Identities X] (x y z u : X) : (T (s x (y*z)) (z*y)) = u → (b (z*y) (x*(K z y))) = u :=
  fun h1 => (e12952 (x*(K z y)) (z*y) u (Eq.trans (congrArg (fun j : X => (T j (z*y))) (e14367 x z y)) h1))
theorem e20887 [Identities X] [FlexibleAll X] (x y z : X) : ((b (x*y) z)*(K x (x*y))) = (T (s z (y*x)) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s z j) (x*y))) (e12464 x y))) (e8813 z (x*y) x)))
theorem e20888 [Identities X] [FlexibleAll X] (x y z : X) : (T (s x (y*z)) (z*y)) = ((b (z*y) x)*(K z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (z*y) x)*j)) (e12907 z y))) (e20887 z y x)))
theorem e20889 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (z*(K x y))) = ((b (x*y) z)*(K x y)) :=
  (e20886 z y x ((b (x*y) z)*(K x y)) (e20888 z y x))
theorem e20890 [Identities X] [FlexibleAll X] (x y z : X) : (T (b (x*y) z) (K x y)) = (b (y*x) (z*(K y x))) :=
  (Eq.symm (e12439 (b (y*x) (z*(K y x))) ((b (y*x) z)*(K y x)) (T (b (x*y) z) (K x y)) (e20889 y x z) (e14219 x y z)))
theorem e20891 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b (y*x) (z*(K y x)))) = (b ((s z (x*y))*y) (z*(K y x))) :=
  (Eq.trans (e16844 x y (z*(K y x))) (congrArg (fun j : X => (b (j*y) (z*(K y x)))) (e14367 z y x)))
theorem e20892 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (T (b (x*y) z) (K x y))) = (b ((s z (x*y))*y) (z*(K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e20890 x y z)))) (e20891 x y z))
theorem e20893 [Identities X] [FlexibleAll X] (x y z : X) : (b ((s x (y*z))*z) (x*(K z y))) = (L y z (b (y*z) x)) :=
  (e12526 (b ((s x (y*z))*z) (x*(K z y))) (L y z (T (b (y*z) x) (K y z))) (L y z (b (y*z) x)) (Eq.symm (e20892 y z x)) (e16789 y z (b (y*z) x) y z))
theorem e20894 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T y x) (s z (y*x))) = (L x y (b (x*y) z)) :=
  (e12526 (L x (T y x) (s z (y*x))) (b ((s z (x*y))*y) (z*(K y x))) (L x y (b (x*y) z)) (e20885 x y z) (e20893 z x y))
theorem e20895 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (s z (y*x))) = (L x y (b (x*y) z)) :=
  (e12526 (L x y (s z (y*x))) (L x (T y x) (s z (y*x))) (L x y (b (x*y) z)) (Eq.symm (e9098 x y (s z (y*x)))) (e20894 x y z))
theorem e20896 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b (y*x) z)) = (L x y (b (x*y) z)) :=
  (e12526 (L x y (b (y*x) z)) (L x y (s z (y*x))) (L x y (b (x*y) z)) (Eq.symm (e16848 x y z)) (e20895 x y z))
theorem e20897 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b (x*y) ((x*(s z x))*y))) = (L x y (L (s (T z y) x) x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e20880 y x z))) (e20896 x y ((x*(s z x))*y))))
theorem e20898 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b (x*y) ((x*(s z x))*y))) = (L x y (L (b x (T z y)) x y)) :=
  (Eq.symm (e12439 (L x y (L (b x (T z y)) x y)) (L x y (L (s (T z y) x) x y)) (L x y (b (x*y) ((x*(s z x))*y))) (Eq.symm (e20879 x y (T z y) x y)) (e20897 x y z)))
theorem e20899 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b (x*y) ((x*(s z x))*y))) = (L x y (b (y*x) (z*y))) :=
  (Eq.trans (e20898 x y z) (congrArg (fun j : X => (L x y j)) (e513 x z y)))
theorem e20900 [Identities X] (x y z u : X) : (L x y (b (x*z) ((x*u)*z))) = (L x y (R (T u (x*z)) x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e901 x z u))) (e15526 x y (b (x*z) ((x*u)*z)))))
theorem e20901 [Identities X] [FlexibleAll X] (x y z u : X) : (T (b x (L x y z)) (x*u)) = (T (b x (L x y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*u))) (e291 x y z))) (e19964 x y z u))
theorem e20902 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(T (b x (L x y z)) u)) = (L x y (T z (x*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e20901 x y z u))) (e18144 x y z (x*u)))
theorem e20903 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (T z (x*u))) = (L x y (T z u)) :=
  (Eq.symm (e19570 x y z u (L x y (T z (x*u))) (e20902 x y z u)))
theorem e20904 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x y (R (T z (x*u)) w v5)) = (L x y (T (R z w v5) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e55 z (x*u) w v5)))) (e20903 x y (R z w v5) u))
theorem e20905 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x y (R (T z (x*u)) w v5)) = (L x y (R (T z u) w v5)) :=
  (Eq.trans (e20904 x y z u w v5) (congrArg (fun j : X => (L x y j)) (Eq.symm (e55 z u w v5))))
theorem e20906 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (b (x*z) ((x*u)*z))) = (L x y (R (T u z) x z)) :=
  (e12526 (L x y (b (x*z) ((x*u)*z))) (L x y (R (T u (x*z)) x z)) (L x y (R (T u z) x z)) (e20900 x y z u) (e20905 x y u z x z))
theorem e20907 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (R (T (s z x) y) x y)) = (L x y (b (y*x) (z*y))) :=
  (Eq.symm (e12526 (L x y (b (y*x) (z*y))) (L x y (b (x*y) ((x*(s z x))*y))) (L x y (R (T (s z x) y) x y)) (Eq.symm (e20899 x y z)) (e20906 x y y (s z x))))
theorem e20908 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (R (s z x) x y)) = (L x y (b (y*x) (z*y))) :=
  (e20878 x y (s z x) x y (L x y (b (y*x) (z*y))) (e20907 x y z))
theorem e20909 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (R (b x z) x y)) = (L x y (b (y*x) (z*y))) :=
  (e12526 (L x y (R (b x z) x y)) (L x y (R (s z x) x y)) (L x y (b (y*x) (z*y))) (Eq.symm (e20877 x y z x y)) (e20908 x y z))
theorem e20910 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (R (b x (b y z)) x y)) = (L x y (b (y*x) (T z y))) :=
  (Eq.trans (e20909 x y (b y z)) (congrArg (fun j : X => (L x y (b (y*x) j))) (Eq.symm (e12473 z y))))
theorem e20911 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (b z (T u y))) = (L x y (b z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e12937 z u y))) (e19682 x y (b z (T u y)) u)))
theorem e20912 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (R (b x (b y z)) x y)) = (L x y (b (y*x) z)) :=
  (e12526 (L x y (R (b x (b y z)) x y)) (L x y (b (y*x) (T z y))) (L x y (b (y*x) z)) (e20910 x y z) (e20911 x y (y*x) z))
theorem e20913 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (R (b x (b y z)) x y)) = (L x y (b y (s z x))) :=
  (e12526 (L x y (R (b x (b y z)) x y)) (L x y (b (y*x) z)) (L x y (b y (s z x))) (e20912 x y z) (e20874 x y z))
theorem e20914 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (R (b x (b y z)) x y)) = (L x y (b y (b x z))) :=
  (Eq.symm (e12439 (L x y (b y (b x z))) (L x y (b y (s z x))) (L x y (R (b x (b y z)) x y)) (Eq.symm (e16843 x y y z)) (e20913 x y z)))
theorem e20915 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (T z (T u w))) = (L x y (T z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (e2581 z u w))) (e16789 x y (T z u) u w))
theorem e20916 [Identities X] (x y z : X) : (b ((T x y)*y) (z*(T x y))) = (L (b y (T z (T x y))) y x) :=
  (e12526 (b ((T x y)*y) (z*(T x y))) (L (b y (T z (T x y))) y (T x y)) (L (b y (T z (T x y))) y x) (Eq.symm (e513 y z (T x y))) (e5149 (b y (T z (T x y))) y x))
theorem e20917 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T y x) (b ((T y x)*x) (z*(T y x)))) = (L x y (R (b x z) x (T y x))) :=
  (Eq.symm (e12526 (L x y (R (b x z) x (T y x))) (L x (T y x) (R (b x z) x (T y x))) (L x (T y x) (b ((T y x)*x) (z*(T y x)))) (Eq.symm (e9098 x y (R (b x z) x (T y x)))) (e20909 x (T y x) z)))
theorem e20918 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T y x) (b ((T y x)*x) (z*(T y x)))) = (L x y (R (b x z) x y)) :=
  (Eq.trans (e20917 x y z) (congrArg (fun j : X => (L x y j)) (e4283 (b x z) x y)))
theorem e20919 [Identities X] [FlexibleAll X] (x y z : X) : (L x (T y x) (L (b x (T z (T y x))) x y)) = (L x y (R (b x z) x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (T y x) j)) (e20916 y x z))) (e20918 x y z))
theorem e20920 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (L (b x (T z (T y x))) x y)) = (L x y (R (b x z) x y)) :=
  (e12526 (L x y (L (b x (T z (T y x))) x y)) (L x (T y x) (L (b x (T z (T y x))) x y)) (L x y (R (b x z) x y)) (Eq.symm (e9098 x y (L (b x (T z (T y x))) x y))) (e20919 x y z))
theorem e20921 [Identities X] [FlexibleAll X] (x y z : X) : (L x y z) = (b ((R z y x)*y) ((z*y)*x)) :=
  (Eq.symm (e12526 (b ((R z y x)*y) ((z*y)*x)) (L x y (R z y x)) (L x y z) (e7665 z y x) (e20871 x y z)))
theorem e20922 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((b x (1:X))*y) (b z (1:X)) (b u (1:X))) = (b (R ((b y (1:X))*x) z u) (1:X)) :=
  (Eq.trans (e13123 ((b x (1:X))*y) z u) (congrArg (fun j : X => (b (R j z u) (1:X))) (e13108 x y)))
theorem e20923 [Identities X] (x y z u w : X) : (x*(L (b x (y*x)) z u)) = w → ((L y z u)*x) = w :=
  fun h1 => (e20102 x y z u w (Eq.trans (congrArg (fun j : X => (x*(L j z u))) (e13 y x)) h1))
theorem e20924 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x (b x y) (b y z)) z) = (y*(L (b y z) (b x y) x)) :=
  (Eq.symm (e12439 (y*(L (b y z) (b x y) x)) (x*((b x y)*(b y z))) (b (a x (b x y) (b y z)) z) (e217 y (b y z) x) (e15542 x y z)))
theorem e20925 [Identities X] [FlexibleAll X] (x y z u : X) : (b (a x (b x y) (b y z)) z) = u → (x*((b x y)*(b y z))) = u :=
  fun h1 => (e19074 y (b y z) x u (Eq.trans (Eq.symm (e20924 x y z)) h1))
theorem e20926 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b y (T z x))) = (a x y (b y (b x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (b y j))) (e12875 z x))) (e17032 x y (T z x))))
theorem e20927 [Identities X] [FlexibleAll X] (x y z u : X) : (b (s (x*y) (b z y)) (x*z)) = u → (a x z (b z y)) = u :=
  fun h1 => (e17497 x z (b z y) u (Eq.trans (congrArg (fun j : X => (b (s (x*j) (b z y)) (x*z))) (e3 z y)) h1))
theorem e20928 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) (b z (T x y))) = (s (y*x) (b z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) j)) (e12933 z x y))) (e17963 x y (b z x)))
theorem e20929 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (x*y) (b z (T x y))) (y*z)) = (a y z (b z (T x y))) :=
  (Eq.symm (Eq.trans (e17530 y z (b z (T x y))) (congrArg (fun j : X => (b (s j (b z (T x y))) (y*z))) (e512 y z x))))
theorem e20930 [Identities X] [FlexibleAll X] (x y z : X) : (b (s (x*y) (b z y)) (x*z)) = (a x z (b z (T y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*z))) (e20928 y x z))) (e20929 y x z))
theorem e20931 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b y (T z x))) = (a x y (b y z)) :=
  (Eq.symm (e20927 x z y (a x y (b y (T z x))) (e20930 x z y)))
theorem e20932 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b y (b x z))) = (a x y (b y z)) :=
  (e12526 (a x y (b y (b x z))) (a x y (b y (T z x))) (a x y (b y z)) (Eq.symm (e20926 x y z)) (e20931 x y z))
theorem e20933 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b (x*y) z)) = (a x y (b y (b x z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e212 y x z))) (e20858 x y (b y (b x z))))
theorem e20934 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b (x*y) z)) = (a x y (b y z)) :=
  (Eq.symm (e12439 (a x y (b y z)) (a x y (b y (b x z))) (a x y (b (x*y) z)) (Eq.symm (e20932 x y z)) (e20933 x y z)))
theorem e20935 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x y) (b (b x y) z)) = (a x (b x y) (b y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x y) (b j z))) (e3 x y))) (e20934 x (b x y) z)))
theorem e20936 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x y) (b (b x y) z)) = (a x (b x y) (b y (x*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b x y) j)) (e215 x y z))) (e20858 x (b x y) (b (b x y) z))))
theorem e20937 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x y) (b y (x*z))) = (a x (b x y) (b y z)) :=
  (Eq.symm (e12526 (a x (b x y) (b y z)) (a x (b x y) (b (b x y) z)) (a x (b x y) (b y (x*z))) (Eq.symm (e20935 x y z)) (e20936 x y z)))
theorem e20938 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x (b x y) (b y (x*z))) ((b x y)*(b (b x y) z))) = ((b x y)*(L (b (b x y) z) (b x y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x (b x y) j) ((b x y)*(b (b x y) z)))) (e215 x y z))) (e19384 x (b x y) (b (b x y) z)))
theorem e20939 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x (b x y) (b y (x*z))) z) = ((b x y)*(L (b (b x y) z) (b x y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x (b x y) (b y (x*z))) j)) (e3 (b x y) z))) (e20938 x y z))
theorem e20940 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x (b x y) (b y (x*z))) z) = ((b x y)*(b y (x*z))) :=
  (Eq.trans (e20939 x y z) (congrArg (fun j : X => ((b x y)*j)) (e215 x y z)))
theorem e20941 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x (b x y) (b y z)) z) = ((b x y)*(b y (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e20937 x y z))) (e20940 x y z))
theorem e20942 [Identities X] [FlexibleAll X] (x y z : X) : ((b x y)*(b y (x*z))) = (x*((b x y)*(b y z))) :=
  (Eq.symm (e20925 x y z ((b x y)*(b y (x*z))) (e20941 x y z)))
theorem e20943 [Identities X] [FlexibleAll X] (x y z : X) : (x*((b x (x*y))*(b (x*y) (y*z)))) = ((b x (x*y))*(L z y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (x*y))*j)) (Eq.symm (e30 z y x)))) (e20942 x (x*y) (y*z))))
theorem e20944 [Identities X] [FlexibleAll X] (x y z : X) : (x*((b x (x*y))*(b (x*y) (y*z)))) = (y*(L z y x)) :=
  (Eq.trans (e20943 x y z) (congrArg (fun j : X => (j*(L z y x))) (e9 x y)))
theorem e20945 [Identities X] [FlexibleAll X] (x y z : X) : (x*(y*(b (x*y) (y*z)))) = (y*(L z y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(j*(b (x*y) (y*z))))) (e9 x y))) (e20944 x y z))
theorem e20946 [Identities X] [FlexibleAll X] (x y z : X) : (b x (x*(L y x z))) = (z*(L (b z y) x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e20945 z x y))) (e17714 x z y))
theorem e20947 [Identities X] [FlexibleAll X] (x y z : X) : (x*(L (b x y) z x)) = (L y z x) :=
  (Eq.symm (e12442 z (L y z x) (x*(L (b x y) z x)) (e20946 z y x)))
theorem e20948 [Identities X] [FlexibleAll X] (x y z : X) : (L (x*y) z y) = ((L x z y)*y) :=
  (Eq.symm (e20923 y x z y (L (x*y) z y) (e20947 y (x*y) z)))
theorem e20949 [Identities X] [FlexibleAll X] (x y z : X) : ((L (b x (1:X)) (b y (1:X)) (b z (1:X)))*(b z (1:X))) = (b (R ((b (b z (1:X)) (1:X))*x) y z) (1:X)) :=
  (Eq.symm (e12526 (b (R ((b (b z (1:X)) (1:X))*x) y z) (1:X)) (L ((b x (1:X))*(b z (1:X))) (b y (1:X)) (b z (1:X))) ((L (b x (1:X)) (b y (1:X)) (b z (1:X)))*(b z (1:X))) (Eq.symm (e20922 x (b z (1:X)) y z)) (e20948 (b x (1:X)) (b z (1:X)) (b y (1:X)))))
theorem e20950 [Identities X] [FlexibleAll X] (x y z : X) : (b (R ((b (b x (1:X)) (1:X))*y) z x) (1:X)) = ((b (R y z x) (1:X))*(b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (1:X)))) (e13124 y z x))) (e20949 y z x)))
theorem e20951 [Identities X] [FlexibleAll X] (x y z : X) : (b (R ((b (b x (1:X)) (1:X))*y) z x) (1:X)) = (b (x*(R y z x)) (1:X)) :=
  (Eq.symm (e12439 (b (x*(R y z x)) (1:X)) ((b (R y z x) (1:X))*(b x (1:X))) (b (R ((b (b x (1:X)) (1:X))*y) z x) (1:X)) (Eq.symm (e13109 (R y z x) x)) (e20950 x y z)))
theorem e20952 [Identities X] [FlexibleAll X] (x y z : X) : (b (R (x*y) z x) (1:X)) = (b (x*(R y z x)) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (j*y) z x) (1:X))) (e12437 x))) (e20951 x y z))
theorem e20953 [Identities X] [FlexibleAll X] (x y z : X) : (R (x*y) z x) = (x*(R y z x)) :=
  (e12494 (R (x*y) z x) (1:X) (x*(R y z x)) (e20952 x y z))
theorem e20954 [Identities X] [FlexibleAll X] (x y z : X) : (b ((R (x*y) z x)*z) (((x*y)*z)*x)) = (L x z (L y x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*z) (((x*y)*z)*x))) (Eq.symm (e20953 x y z)))) (e19264 x y z))
theorem e20955 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (L z x y)) = (L x y (x*z)) :=
  (Eq.symm (e12526 (L x y (x*z)) (b ((R (x*z) y x)*y) (((x*z)*y)*x)) (L x y (L z x y)) (e20921 x y (x*z)) (e20954 x z y)))
theorem e20956 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (L z x y)) = (L x y z) :=
  (Eq.symm (e12439 (L x y z) (L x y (x*z)) (L x y (L z x y)) (Eq.symm (e20544 x y z)) (e20955 x y z)))
theorem e20957 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b x (T z (T y x)))) = (L x y (R (b x z) x y)) :=
  (Eq.symm (e12526 (L x y (R (b x z) x y)) (L x y (L (b x (T z (T y x))) x y)) (L x y (b x (T z (T y x)))) (Eq.symm (e20920 x y z)) (e20956 x y (b x (T z (T y x))))))
theorem e20958 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (R (b x z) x y)) = (L x y (T z (T y x))) :=
  (Eq.symm (e12526 (L x y (T z (T y x))) (L x y (b x (T z (T y x)))) (L x y (R (b x z) x y)) (Eq.symm (e20543 x y (T z (T y x)))) (e20957 x y z)))
theorem e20959 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (R (b x z) x y)) = (L x y (T z y)) :=
  (Eq.symm (e12439 (L x y (T z y)) (L x y (T z (T y x))) (L x y (R (b x z) x y)) (Eq.symm (e20915 x y z y x)) (e20958 x y z)))
theorem e20960 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (R (b x z) x y)) = (L x y z) :=
  (Eq.symm (e12439 (L x y z) (L x y (T z y)) (L x y (R (b x z) x y)) (Eq.symm (e5149 x y z)) (e20959 x y z)))
theorem e20961 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (b y (b x z))) = (L x y (b y z)) :=
  (e12526 (L x y (b y (b x z))) (L x y (R (b x (b y z)) x y)) (L x y (b y z)) (Eq.symm (e20914 x y z)) (e20960 x y (b y z)))
theorem e20962 [Identities X] [FlexibleAll X] (x y z : X) : (b ((s x (y*z))*y) x) = (L z y (b y x)) :=
  (e12526 (b ((s x (y*z))*y) x) (L z y (b y (b z x))) (L z y (b y x)) (Eq.symm (e20876 z y x)) (e20961 z y x))
theorem e20963 [Identities X] [FlexibleAll X] (x y z : X) : (b ((s x (y*(b y z)))*y) x) = (b x ((s x y)*z)) :=
  (Eq.symm (e12439 (b x ((s x y)*z)) (L (b y z) y (b y x)) (b ((s x (y*(b y z)))*y) x) (Eq.symm (e12553 y z x)) (e20962 x y (b y z))))
theorem e20964 [Identities X] [FlexibleAll X] (x y z : X) : (b ((s x y)*z) x) = (b x ((s x z)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s x j)*z) x)) (e3 z y))) (e20963 x z y))
theorem e20965 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x y) x (b y z)) = (b z ((s z x)*y)) :=
  (e12548 z y x (b z ((s z x)*y)) (e20964 z y x))
theorem e20966 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (b x y) z) (b x y) (b z y)) = (b y (x*z)) :=
  (Eq.trans (e20965 (b x y) z y) (congrArg (fun j : X => (b y (j*z))) (e165 y x)))
theorem e20967 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x y (a z y (K u w))) = v5 → x = v5 :=
  fun h1 => (e19768 x y (b z u) z w v5 (Eq.trans (congrArg (fun j : X => (L x y j)) (e15503 z u y w)) h1))
theorem e20968 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y (a z y (K u w))) = x :=
  (Eq.symm (e20967 x y z u w (L x y (a z y (K u w))) rfl))
theorem e20969 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R x y (a z u (K w v5))) = (L x y (K (a z u w) v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x y j)) (Eq.symm (e12590 z u w v5)))) (e10916 x y (a z u w) v5))
theorem e20970 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R x y (a z u (K w v5))) = (L x y (a z u (K w v5))) :=
  (Eq.trans (e20969 x y z u w v5) (congrArg (fun j : X => (L x y j)) (Eq.symm (e12590 z u w v5))))
theorem e20971 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x (a y z u) (K w v5)) = (L x v5 (a y z (K u w))) :=
  (Eq.trans (e15516 x (a y z u) w v5) (congrArg (fun j : X => (L x v5 j)) (Eq.symm (e12590 y z u w))))
theorem e20972 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (b x (1:X)) (a y z u) (K w (b v5 (1:X)))) = (b (R x v5 (b (a y z (K u w)) (1:X))) (1:X)) :=
  (Eq.symm (e12439 (b (R x v5 (b (a y z (K u w)) (1:X))) (1:X)) (L (b x (1:X)) (b v5 (1:X)) (a y z (K u w))) (L (b x (1:X)) (a y z u) (K w (b v5 (1:X)))) (Eq.symm (e17613 x v5 (a y z (K u w)))) (e20971 (b x (1:X)) y z u w (b v5 (1:X)))))
theorem e20973 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (R x y (b (a z u (K w v5)) (1:X))) (1:X)) = (L (b x (1:X)) (a z u w) (K y v5)) :=
  (Eq.symm (e12526 (L (b x (1:X)) (a z u w) (K y v5)) (L (b x (1:X)) (a z u w) (K v5 (b y (1:X)))) (b (R x y (b (a z u (K w v5)) (1:X))) (1:X)) (Eq.symm (e15858 (b x (1:X)) (a z u w) v5 y)) (e20972 x z u w v5 y)))
theorem e20974 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (b (R x y ((a z u (K w v5))*(1:X))) (1:X)) = (L (b x (1:X)) (a v5 u w) (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x y j) (1:X))) (e14546 v5 u w z (1:X)))) (e20973 x y v5 u w z))
theorem e20975 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (b x (1:X)) (a y z u) (K w v5)) = (b (R x w (a v5 z (K u y))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R x w j) (1:X))) (e11 (a v5 z (K u y))))) (e20974 x w v5 z u y)))
theorem e20976 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (b x (1:X)) (a y z u) (K w v5)) = (b (L x w (a v5 z (K u y))) (1:X)) :=
  (Eq.trans (e20975 x y z u w v5) (congrArg (fun j : X => (b j (1:X))) (e20970 x w v5 z u y)))
theorem e20977 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R x (b (a y z u) (1:X)) (b (K w v5) (1:X))) = (b (L (b x (1:X)) v5 (a y z (K u w))) (1:X)) :=
  (Eq.trans (e13119 x (a y z u) (K w v5)) (congrArg (fun j : X => (b j (1:X))) (e20971 (b x (1:X)) y z u w v5)))
theorem e20978 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R x (b (a y z u) (1:X)) (b (K w v5) (1:X))) = (L (b (b x (1:X)) (1:X)) (a w z u) (K v5 y)) :=
  (Eq.symm (e12439 (L (b (b x (1:X)) (1:X)) (a w z u) (K v5 y)) (b (L (b x (1:X)) v5 (a y z (K u w))) (1:X)) (R x (b (a y z u) (1:X)) (b (K w v5) (1:X))) (e20976 (b x (1:X)) w z u v5 y) (e20977 x y z u w v5)))
theorem e20979 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R x (b (a y z u) (1:X)) (b (K w v5) (1:X))) = (L x (a w z u) (K v5 y)) :=
  (Eq.trans (e20978 x y z u w v5) (congrArg (fun j : X => (L j (a w z u) (K v5 y))) (e12437 x)))
theorem e20980 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R x (b (a y z u) (1:X)) (K w v5)) = (L x (a v5 z u) (K w y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (b (a y z u) (1:X)) j)) (e2399 v5 w))) (e20979 x y z u v5 w))
theorem e20981 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x (b (a y z u) (1:X)) (K w v5)) = (L x (a v5 z u) (K w y)) :=
  (e18402 x (b (a y z u) (1:X)) w v5 (L x (a v5 z u) (K w y)) (e20980 x y z u w v5))
theorem e20982 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x (a y z u) (K w v5)) = (L x y (K w (a v5 z u))) :=
  (Eq.symm (e18622 x (a v5 z u) w y (L x (a y z u) (K w v5)) (e20981 x v5 z u w y)))
theorem e20983 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L x (a y z u) (K w v5)) = (L x y (a w z (K u v5))) :=
  (Eq.trans (e20982 x y z u w v5) (congrArg (fun j : X => (L x y j)) (Eq.symm (e13311 w z u v5))))
theorem e20984 [Identities X] [FlexibleAll X] (x y z u w : X) : (K x (L y z (a u u w))) = (K x y) :=
  (e14323 (a u u w) z (K x y) x y (e20263 u w z x y))
theorem e20985 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (L x y z) u (a w v5 x)) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e17128 x u w v5))) (e190 x u (a w v5 x) y z)))
theorem e20986 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (s ((a x y z)*u) (L z w v5)) = ((a x y z)*(s u (L z w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((a x y z)*u) j)) (e20985 z w v5 (s u (L z w v5)) x y))) (e1577 (a x y z) u (L z w v5)))
theorem e20987 [Identities X] [FlexibleAll X] (x y z : X) : (b x y) = z → (T (s y x) y) = z :=
  fun h1 => (e12997 (s y x) y z (Eq.trans (congrArg (fun j : X => (b j y)) (e97 y x)) h1))
theorem e20988 [Identities X] (x y z u : X) : (b (x*(a y z x)) ((a y z x)*u)) = (L (b x u) x (a y z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j u) x (a y z x))) (e17243 x y z))) (e12753 x (a y z x) u)))
theorem e20989 [Identities X] [FlexibleAll X] (x y z : X) : (b (L x y (b y x)) ((a y y x)*z)) = (L (b x z) x (a y y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((a y y x)*z))) (Eq.symm (e19196 x y)))) (e20988 x y y z))
theorem e20990 [Identities X] [FlexibleAll X] (x y z : X) : (T (s ((a x x y)*z) (L y x (b x y))) ((a x x y)*z)) = (L (b y z) y (a x x y)) :=
  (e20987 (L y x (b x y)) ((a x x y)*z) (L (b y z) y (a x x y)) (e20989 y x z))
theorem e20991 [Identities X] [FlexibleAll X] (x y z : X) : (T ((a x x y)*(s z (L y x (b x y)))) ((a x x y)*z)) = (L (b y z) y (a x x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j ((a x x y)*z))) (e20986 x x y z x (b x y)))) (e20990 x y z))
theorem e20992 [Identities X] [FlexibleAll X] (x y z : X) : (T ((a x x y)*(s z (L y x (b x y)))) z) = (L (b y z) y (a x x y)) :=
  (Eq.symm (e12526 (L (b y z) y (a x x y)) (T ((a x x y)*(s z (L y x (b x y)))) ((a x x y)*z)) (T ((a x x y)*(s z (L y x (b x y)))) z) (Eq.symm (e20991 x y z)) (e20327 ((a x x y)*(s z (L y x (b x y)))) x y z)))
theorem e20993 [Identities X] [FlexibleAll X] (x y z u : X) : (T ((a x x y)*(s z u)) z) = ((a x x y)*(b u z)) :=
  (Eq.trans (e20761 x y (s z u) z) (congrArg (fun j : X => ((a x x y)*j)) (e12746 z u)))
theorem e20994 [Identities X] [FlexibleAll X] (x y z : X) : ((a x x y)*(b (L y x (b x y)) z)) = (L (b y z) y (a x x y)) :=
  (Eq.symm (e12526 (L (b y z) y (a x x y)) (T ((a x x y)*(s z (L y x (b x y)))) z) ((a x x y)*(b (L y x (b x y)) z)) (Eq.symm (e20992 x y z)) (e20993 x y z (L y x (b x y)))))
theorem e20995 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K z (u*y))) = (L x u (K y z)) :=
  (Eq.symm (e12439 (L x u (K y z)) (L x (K y u) z) (L x y (K z (u*y))) (Eq.symm (e16823 x y u z)) (e16825 x y z u)))
theorem e20996 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (b (L y z (b z y)) u) (K w (L (b y u) y (a z z y)))) = (L x (a z z y) (K (b (L y z (b z y)) u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b (L y z (b z y)) u) (K w j))) (e20994 z y u))) (e20995 x (b (L y z (b z y)) u) w (a z z y)))
theorem e20997 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (a y y z) (K (b (L z y (b y z)) u) w)) = (L x (b (L z y (b y z)) u) (K w (b z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (b (L z y (b y z)) u) j)) (e20984 w (b z u) z y z))) (e20996 x z y u w)))
theorem e20998 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (a y y z) (K u (b w (L z y (b y z))))) = (L x (b (L z y (b y z)) w) (K u (b z w))) :=
  (e18655 x (a y y z) (L z y (b y z)) w u (L x (b (L z y (b y z)) w) (K u (b z w))) (e20997 x y z w u))
theorem e20999 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (b (L y z (b z y)) u) (K w (b y u))) = (L x (a z z y) (K w (b u y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (a z z y) j)) (e19888 w u y z))) (e20998 x z y w u)))
theorem e21000 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (b (L y z (b z y)) u) (K w (b y u))) = (L x z (a w z (K y (b u y)))) :=
  (Eq.symm (e12439 (L x z (a w z (K y (b u y)))) (L x (a z z y) (K w (b u y))) (L x (b (L y z (b z y)) u) (K w (b y u))) (Eq.symm (e20983 x z z y w (b u y))) (e20999 x y z u w)))
theorem e21001 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x (b (L y z (b z y)) u) (K w (b y u))) = x :=
  (Eq.symm (e12439 x (L x z (a w z (K y (b u y)))) (L x (b (L y z (b z y)) u) (K w (b y u))) (Eq.symm (e20968 x z w y (b u y))) (e21000 x y z u w)))
theorem e21002 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (s x (b x y)) (b (L z u (b u z)) w) (K v5 (b z w))) = (x*(b y x)) :=
  (Eq.symm (e12439 (x*(b y x)) (s x (b x y)) (L (s x (b x y)) (b (L z u (b u z)) w) (K v5 (b z w))) (Eq.symm (e12762 x y)) (e21001 (s x (b x y)) z u w v5)))
theorem e21003 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (L (s x (L (b (b y x) z) (b y x) (b z x))) (b (L u w (b w u)) v5) (K v6 (b u v5))) = (x*(b (y*z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (s x j) (b (L u w (b w u)) v5) (K v6 (b u v5)))) (Eq.symm (e20966 y x z)))) (e21002 x (y*z) u w v5 v6))
theorem e21004 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (L ((s x y)*(b z x)) (b (L u w (b w u)) v5) (K v6 (b u v5))) = (x*(b (z*y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (b (L u w (b w u)) v5) (K v6 (b u v5)))) (e12547 x (b z x) y))) (e21003 x z y u w v5 v6))

/-- Equational goal from uflex_to_mbol.pf, goal 1. -/
theorem e21005 [Identities X] [FlexibleAll X] (x y z : X) : ((s x y)*(b z x)) = (x*(b (z*y) x)) :=
  (e12493 ((s x y)*(b z x)) (b (L (1:X) (1:X) (b (1:X) (1:X))) (1:X)) (b (1:X) (1:X)) (x*(b (z*y) x)) (e21004 x y z (1:X) (1:X) (1:X) (b (b (L (1:X) (1:X) (b (1:X) (1:X))) (1:X)) (1:X))))
theorem e21006 [Identities X] [FlexibleAll X] (x y z u : X) : (a (K x y) z u) = (K (a u z y) x) :=
  (Eq.symm (e12439 (K (a u z y) x) (a u z (K y x)) (a (K x y) z u) (Eq.symm (e12590 u z y x)) (e12608 x y z u)))
theorem e21007 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x (1:X)) y) = (b x z) → (K y x) = z :=
  fun h1 => (e12576 x (K y x) z (Eq.trans (Eq.symm (e12955 x y)) h1))
theorem e21008 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a y z (K u x))) = (T x (a z y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e15513 y z u x)))) (e15535 x y u z))
theorem e21009 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T x (a y z u)) u) = (T x (L u y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (e21008 x z y u))) (e10239 x z y u))
theorem e21010 [Identities X] [FlexibleAll X] (x y z u w : X) : (T x (L y z u)) = (T w y) → (T x (a z u y)) = w :=
  fun h1 => (e12483 (T x (a z u y)) y w (Eq.trans (e21009 x z u y) h1))
theorem e21011 [Identities X] [FlexibleAll X] (x y z u : X) : (b x (T (T (T y (b x (1:X))) z) u)) = (s (T (T y z) u) x) :=
  (e12977 (T (T (T y (b x (1:X))) z) u) (T (T (T y z) u) (b x (1:X))) x (s (T (T y z) u) x) (Eq.symm (e5687 y z u (b x (1:X)))) (Eq.symm (e13233 (T (T y z) u) x)))
theorem e21012 [Twice X] (x y z : X) : (K (K x y) z) = (1:X) :=
  Twice.rule x y z
theorem e21013 [Twice X] (x y z : X) : (T (K x y) z) = (K x y) :=
  (e627 (K x y) z (e21012 x y z))
theorem e21014 [Twice X] (x y z : X) : (T x (K y z)) = x :=
  (e1 (K y z) x (e21013 y z x))
theorem e21015 [Twice X] (x y z : X) : (b (K x y) (z*(K x y))) = z :=
  (e12526 (b (K x y) (z*(K x y))) (T z (K x y)) z (Eq.symm (e13 z (K x y))) (e21014 z x y))
theorem e21016 [Twice X] (x y z u w : X) : (x*((K y z)*u)) = w → (x*(u*(K y z))) = w :=
  fun h1 => (e12527 x (K y z) (u*(K y z)) w (Eq.trans (congrArg (fun j : X => (x*((K y z)*j))) (e21015 y z u)) h1))
theorem e21017 [Identities X] [Twice X] (x y z u : X) : ((K x y)*(x*z)) = u → (x*(z*(K x y))) = u :=
  fun h1 => (e21016 x x y z u (Eq.trans (Eq.symm (e10936 x y z)) h1))
theorem e21018 [Identities X] [Twice X] (x y z : X) : (x*(y*(K x z))) = ((T x z)*y) :=
  (e21017 x z y ((T x z)*y) (e2577 x z y))
theorem e21019 [Identities X] [Twice X] (x y z : X) : ((b (T x y) z)*(K x y)) = (b x z) :=
  (Eq.symm (e12977 z ((T x y)*(b (T x y) z)) x ((b (T x y) z)*(K x y)) (Eq.symm (e3 (T x y) z)) (e21018 x (b (T x y) z) y)))
theorem e21020 [Identities X] (x y z u : X) : (K (b (L (s (1:X) x) y z) (1:X)) u) = (L (K x u) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K j u) y z)) (e97 (1:X) x))) (e2383 (s (1:X) x) u y z)))
theorem e21021 [Twice X] (x y z : X) : (s x (K y z)) = (b (K y z) x) :=
  (Eq.symm (e12526 (b (K y z) x) (T (s x (K y z)) (K y z)) (s x (K y z)) (Eq.symm (e43 x (K y z))) (e21014 (s x (K y z)) y z)))
theorem e21022 (x y z u : X) : ((s x (b y x))*z) = u → (y*z) = u :=
  fun h1 => (Eq.symm (e12469 (y*z) z u (Eq.trans (congrArg (fun j : X => (j*z)) (e5785 y z x)) h1)))
theorem e21023 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(b (y*(b z x)) x)) = u → (z*(b y x)) = u :=
  fun h1 => (e21022 x z (b y x) u (Eq.trans (e21005 x (b z x) y) h1))
theorem e21024 [Twice X] (x y z : X) : ((K x y)*z) = (z*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*j)) (e21013 x y z))) (e23 z (K x y))))
theorem e21025 [Identities X] [FlexibleAll X] (x y z : X) : (x*(b ((b y x)*z) x)) = ((s x z)*(T y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x z)*j)) (Eq.symm (e12460 y x)))) (e21005 x z (b y x))))
theorem e21026 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (x*(b ((K y z)*(b u x)) x)) = ((s x (K y z))*(T u x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b j x))) (Eq.symm (e21024 y z (b u x))))) (e21025 x u (K y z)))
theorem e21027 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((s x (K y z))*(T u x)) = (u*(b (K y z) x)) :=
  (Eq.symm (e21023 x (K y z) u ((s x (K y z))*(T u x)) (e21026 x y z u)))
theorem e21028 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((b (K x y) z)*(T u z)) = (u*(b (K x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T u z))) (e21021 z x y))) (e21027 z x y u))
theorem e21029 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (K y z) u)) = (T x u) :=
  (Eq.symm (e448 (b (K y z) u) x u (T x (b (K y z) u)) (e21028 y z u (T x (b (K y z) u)))))
theorem e21030 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*(K z u))) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e21015 z u y))) (e21029 x z u (y*(K z u)))))
theorem e21031 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : (T x (y*(L (K z u) w v5))) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e21020 z w v5 u))) (e21030 x y (b (L (s (1:X) z) w v5) (1:X)) u))
theorem e21032 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(z*(K u w)))) = (T x (y*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e37 y z (K u w)))) (e21031 x (y*z) u w z y))
theorem e21033 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T x (y*(b (T z u) w))) = (T x (y*(b z w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e21019 z u w))) (e21032 x y (b (T z u) w) z u)))
theorem e21034 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (y*(s z u))) = (T x (y*(b u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (y*j))) (e2717 u z))) (e21032 x y (b u z) u (b u z)))
theorem e21035 [Identities X] [FlexibleAll X] (x y z u : X) : (b (T (T (T x (b y (1:X))) z) u) y) = (s y (T (T x z) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e5687 x z u (b y (1:X))))) (e15136 (T (T x z) u) y))
theorem e21036 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x y) ((b y x)*z)) = ((b x y)*(K z (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*j)) (e12585 (b y x) z))) (e12945 x y ((b y x)*z))))
theorem e21037 [Identities X] [FlexibleAll X] (x y z : X) : (T (b x y) ((b y x)*z)) = (T (b x y) z) :=
  (Eq.symm (e12439 (T (b x y) z) ((b x y)*(K z (b y x))) (T (b x y) ((b y x)*z)) (Eq.symm (e12945 x y z)) (e21036 x y z)))
theorem e21038 [Twice X] (x y : X) : (b (K x y) (x*y)) = (y*x) :=
  (Eq.symm (e12526 (y*x) (s (x*y) (K x y)) (b (K x y) (x*y)) (Eq.symm (e11678 x y)) (e21021 (x*y) x y)))
theorem e21039 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (y*z)) = (T x (z*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e21038 z y))) (e21029 x z y (z*y)))
theorem e21040 [Identities X] [FlexibleAll X] (x y : X) : (T x y) = ((K (b y x) y)*x) :=
  (Eq.symm (e12439 ((K (b y x) y)*x) ((b y x)*y) (T x y) (e3452 y x) (e12473 x y)))
theorem e21041 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((K y z)*u)) = (T x u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e9 (K y z) u))) (e21029 x y z ((K y z)*u))))
theorem e21042 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (T y z)) = (T x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (Eq.symm (e21040 y z)))) (e21041 x (b z y) z y))
theorem e21043 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (T y z)) = (b y (x*y)) :=
  (Eq.symm (e12439 (b y (x*y)) (T x y) (T x (T y z)) (Eq.symm (e13 x y)) (e21042 x y z)))
theorem e21044 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (T y z)) = u → (T x y) = u :=
  fun h1 => (e12505 y x u (Eq.trans (Eq.symm (e21043 x y z)) h1))
theorem e21045 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b y (z*y))) = u → (T x z) = u :=
  fun h1 => (e21044 x z y u (Eq.trans (congrArg (fun j : X => (T x j)) (e13 z y)) h1))
theorem e21046 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (s y z)) = (T x (b z y)) :=
  (Eq.symm (e12526 (T x (b z y)) (T x (T (s y z) y)) (T x (s y z)) (Eq.symm (e6782 x y z)) (e21042 x (s y z) y)))
theorem e21047 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (y*(s (1:X) z))) = (T x (b z y)) :=
  (Eq.symm (e12439 (T x (b z y)) (T x (s y z)) (T x (y*(s (1:X) z))) (Eq.symm (e21046 x y z)) (e11559 x y z)))
theorem e21048 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T x (y*(b z (1:X)))) = (T x (b z y)) :=
  (e12526 (T x (y*(b z (1:X)))) (T x (y*(s (1:X) z))) (T x (b z y)) (Eq.symm (e21034 x y (1:X) z)) (e21047 x y z))
theorem e21049 (x y z u : X) : x = y → (b z u) = y → (s u x) = z :=
  fun h1 h2 => (e16899 (s u x) u y z (Eq.trans (e97 u x) h1) h2)
theorem e21050 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b (y*z) y)) = (K z x) :=
  (e12524 (b (y*z) y) x (K z x) (e6813 y z x))
theorem e21051 [Identities X] [FlexibleAll X] (x y z u : X) : ((x*y)*(K z (b (u*y) u))) = (x*(T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e21050 z u y)))) (e2442 x y z))
theorem e21052 [Identities X] [FlexibleAll X] (x y z : X) : (s x (x*(T y z))) = (T (s x (x*y)) z) :=
  (e21049 (x*(T y z)) ((x*y)*(K z (b (x*y) x))) (T (s x (x*y)) z) x (Eq.symm (e21051 x y z x)) (e10160 x (x*y) z))
theorem e21053 [Identities X] [FlexibleAll X] (x y z : X) : ((T (T x (b y (1:X))) z)*y) = (y*(T x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(T j z))) (e12482 x y))) (e6458 y x (b y (1:X)) z)))
theorem e21054 [Identities X] [FlexibleAll X] (x y : X) : (x*(s x (y*x))) = (s x y) :=
  (e12642 x (s x y) (s x (y*x)) (Eq.symm (e12881 x y)))
theorem e21055 [Identities X] [FlexibleAll X] (x y z : X) : (s x (T (T y (b x (1:X))) z)) = (x*(s x (x*(T y z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(s x j))) (e21053 y x z))) (e21054 x (T (T y (b x (1:X))) z))))
theorem e21056 [Identities X] [FlexibleAll X] (x y z : X) : (x*(s x (x*(T (b y x) z)))) = (s x (T (s x y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (T j z))) (e12798 y x))) (e21055 x (b y x) z)))
theorem e21057 [Identities X] [FlexibleAll X] (x y z : X) : (x*(T (s x (x*(b y x))) z)) = (s x (T (s x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e21052 x (b y x) z))) (e21056 x y z))
theorem e21058 [Identities X] [FlexibleAll X] (x y z : X) : (s x (T (s x y) z)) = (x*(T (s y x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T j z))) (e12922 x y))) (e21057 x y z)))
theorem e21059 [Identities X] [FlexibleAll X] (x y z : X) : (x*(b ((s x y)*z) x)) = ((s x z)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x z)*j)) (e97 x y))) (e21005 x z (s x y))))
theorem e21060 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*(b (y*z) x)) (b y x)) = (s x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b y x))) (e21005 x z y))) (e15 (s x z) (b y x)))
theorem e21061 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*(b y x)) (b z x)) = (s x (b z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(b j x)) (b z x))) (e3 z y))) (e21060 x z (b z y)))
theorem e21062 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((s x y)*z) (b u x)) = (s x (b u ((s x z)*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b u x))) (e21059 x z y))) (e21061 x ((s x z)*y) u))
theorem e21063 [Identities X] [Twice X] (x y z u : X) : ((K x y)*(y*z)) = u → (y*(z*(K x y))) = u :=
  fun h1 => (e21016 y x y z u (Eq.trans (Eq.symm (e3474 x y z)) h1))
theorem e21064 [Identities X] [Twice X] (x y z : X) : ((b x y)*(z*(K x (b x y)))) = ((s y x)*z) :=
  (e21063 x (b x y) z ((s y x)*z) (e13813 x y z))
theorem e21065 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((b x y)*(z*(K x y))) = ((s y x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*(z*j))) (e12514 x y))) (e21064 x y z))
theorem e21066 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (s ((s x y)*z) (b y x)) = (T (z*(K y x)) (b x y)) :=
  (e12962 ((s x y)*z) ((b y x)*(z*(K y x))) (T (z*(K y x)) (b x y)) (b y x) (Eq.symm (e21065 y x z)) (e12841 (z*(K y x)) x y))
theorem e21067 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (s x (b y ((s x z)*y))) = (T (z*(K y x)) (b x y)) :=
  (e12526 (s x (b y ((s x z)*y))) (s ((s x y)*z) (b y x)) (T (z*(K y x)) (b x y)) (Eq.symm (e21062 x y z y)) (e21066 x y z))
theorem e21068 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T (x*(K y z)) (b z y)) = (s z (T (s z x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s z j)) (Eq.symm (e13 (s z x) y)))) (e21067 z y x)))
theorem e21069 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T (x*(K y z)) (b z y)) = (z*(T (s x z) y)) :=
  (Eq.symm (e12439 (z*(T (s x z) y)) (s z (T (s z x) y)) (T (x*(K y z)) (b z y)) (Eq.symm (e21058 z x y)) (e21068 x y z)))
theorem e21070 (x y z u : X) : x = y → (b z u) = y → (z*x) = u :=
  fun h1 h2 => (e13252 z (z*x) y u (Eq.trans (e9 z x) h1) h2)
theorem e21071 (x y z u : X) : x = y → (s z u) = y → (x*u) = z :=
  fun h1 h2 => (e13025 (x*u) u y z (Eq.trans (e15 x u) h1) h2)
theorem e21072 [Twice X] (x y z : X) : (s ((K x y)*z) (K x y)) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s ((K x y)*z) j)) (e21013 x y z))) (e450 (K x y) z))
theorem e21073 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((T x (T y z))*(K u w)) = ((K u w)*(T x y)) :=
  (e21071 (T x (T y z)) (T x y) ((K u w)*(T x y)) (K u w) (e21042 x y z) (e21072 u w (T x y)))
theorem e21074 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (b (T x (T y z)) x) = (K y x) :=
  (e12977 x ((K y x)*(T x y)) (T x (T y z)) (K y x) (Eq.symm (e2466 y x)) (e21073 x y z y x))
theorem e21075 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (K (T x y) z) = (K x z) :=
  (e12526 (K (T x y) z) (b (T z (T x y)) z) (K x z) (e2347 (T x y) z) (e21074 z x y))
theorem e21076 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (K ((b x y)*x) z) = (K y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e12473 y x))) (e21075 y x z))
theorem e21077 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (K (x*(K y z)) u) = (s u (T u x)) :=
  (Eq.symm (e21049 (T u x) (T u (x*(K y z))) (K (x*(K y z)) u) u (Eq.symm (e21030 u x y z)) (Eq.symm (e5982 u (x*(K y z))))))
theorem e21078 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (K (x*(K y z)) u) = (K x u) :=
  (Eq.symm (e12439 (K x u) (s u (T u x)) (K (x*(K y z)) u) (e3296 x u) (e21077 x y z u)))
theorem e21079 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (K (b (K x y) z) u) = (K z u) :=
  (Eq.symm (e12526 (K z u) (K ((b (K x y) z)*(K x y)) u) (K (b (K x y) z) u) (Eq.symm (e21076 (K x y) z u)) (e21078 (b (K x y) z) x y u)))
theorem e21080 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((b (K x y) z)*(K z u)) = (T (b (K x y) z) u) :=
  (e21070 (K z u) (K (b (K x y) z) u) (b (K x y) z) (T (b (K x y) z) u) (Eq.symm (e21079 x y z u)) (Eq.symm (e2348 (b (K x y) z) u)))
theorem e21081 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (((K x y)*z)*(K z u)) = (T (b (K y x) z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z u))) (e2524 y x z))) (e21080 y x z u))
theorem e21082 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (b (K x y) z) u) = ((K y x)*(T z u)) :=
  (Eq.symm (e12930 (K y x) z u (T (b (K x y) z) u) (e21081 y x z u)))
theorem e21083 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((K x y)*(T (z*(K y x)) u)) = (T z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j u)) (e21015 y x z))) (e21082 y x (z*(K y x)) u)))
theorem e21084 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((K x y)*(x*(T (s z x) y))) = (T z (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e21069 z y x))) (e21083 x y z (b x y)))
theorem e21085 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((T x y)*(T (s z x) y)) = (T z (b x y)) :=
  (e13391 x y (T (s z x) y) (T z (b x y)) (e21084 x y z))
theorem e21086 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((T x (b y z))*(T (s u x) (b (b z y) (1:X)))) = (T u (b x (b (b z y) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (s u x) (b (b z y) (1:X))))) (e2628 x z y))) (e21085 x (b (b z y) (1:X)) u))
theorem e21087 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((T x (b y z))*(T (s u x) (b y z))) = (T u (b x (b (b z y) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (b y z))*j)) (e2628 (s u x) z y))) (e21086 x y z u))
theorem e21088 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b y (b (b z u) (1:X)))) = (T x (b y (b u z))) :=
  (Eq.symm (e12526 (T x (b y (b u z))) ((T y (b u z))*(T (s x y) (b u z))) (T x (b y (b (b z u) (1:X)))) (Eq.symm (e21085 y (b u z) x)) (e21087 y u z x)))
theorem e21089 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (b y x) (b z u))) = (T x (y*(b (b u z) (1:X)))) :=
  (e12526 (T x (b (b y x) (b z u))) (T x (b (b y x) (b (b u z) (1:X)))) (T x (y*(b (b u z) (1:X)))) (Eq.symm (e21088 x (b y x) u z)) (e17731 x y (b (b u z) (1:X))))
theorem e21090 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (b y x) (b z u))) = (T x (b (b u z) y)) :=
  (Eq.symm (e12439 (T x (b (b u z) y)) (T x (y*(b (b u z) (1:X)))) (T x (b (b y x) (b z u))) (Eq.symm (e21048 x y (b u z))) (e21089 x y z u)))
theorem e21091 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (b (b y z) u)) = (T x (u*(b z y))) :=
  (Eq.symm (e12526 (T x (u*(b z y))) (T x (b (b u x) (b z y))) (T x (b (b y z) u)) (Eq.symm (e17731 x u (b z y))) (e21090 x u z y)))
theorem e21092 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((y*(b z u))*(b u z))) = (T x y) :=
  (Eq.symm (e21045 x (b z u) y (T x ((y*(b z u))*(b u z))) (e21091 x z u (y*(b z u)))))
theorem e21093 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x ((b y z)*((b z y)*u))) = (T x u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e12842 u z y))) (e21092 x u z y))
theorem e21094 [Identities X] (x y z u : X) : (b x (y*(z*(T (b z (b y x)) u)))) = (K (b (b x (y*z)) (1:X)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e357 y z x u))) (e2378 x (y*z) u))
theorem e21095 [Identities X] (x y z u : X) : (x*(K (b (y*z) x) u)) = (y*(z*(T (b z (b y x)) u))) :=
  (e21070 (K (b (y*z) x) u) (K (b (b x (y*z)) (1:X)) u) x (y*(z*(T (b z (b y x)) u))) (Eq.symm (e2504 x (y*z) u)) (e21094 x y z u))
theorem e21096 [FlexibleAll X] (x y : X) : (K (b x y) x) = (b y (T y x)) :=
  (Eq.symm (e12977 (T y x) ((b x y)*x) y (K (b x y) x) (e12473 y x) (e7 y x)))
theorem e21097 [FlexibleAll X] (x y z : X) : (x*(K (b y x) y)) = z → (T x y) = z :=
  fun h1 => (Eq.symm (e12452 x (T x y) z (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e21096 y x))) h1)))
theorem e21098 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(y*(T (b y (b x z)) (x*y)))) = u → (T z (x*y)) = u :=
  fun h1 => (e21097 z (x*y) u (Eq.trans (e21095 z x y (x*y)) h1))
theorem e21099 [Identities X] (x y z u : X) : ((L x y z)*(z*y)) = u → (z*(y*(T x (z*y)))) = u :=
  fun h1 => (e13194 z y (T x (z*y)) u (Eq.trans (e77 (z*y) x y z) h1))
theorem e21100 (x y z u : X) : (x*y) = (z*u) → (b z (x*y)) = u :=
  fun h1 => (e13756 x (x*y) z u (Eq.trans (congrArg (fun j : X => (x*j)) (e9 x y)) h1))
theorem e21101 [Identities X] (x y z u w v5 : X) : (x*(L (T y x) z u)) = (w*v5) → (b w ((L y z u)*x)) = v5 :=
  fun h1 => (e21100 (L y z u) x w v5 (Eq.trans (Eq.symm (e77 x y z u)) h1))
theorem e21102 [Identities X] (x y z : X) : (b x ((L y z x)*(z*x))) = ((T z x)*(T y (z*x))) :=
  (e21101 (z*x) y z x x ((T z x)*(T y (z*x))) (e6363 z x (T y (z*x))))
theorem e21103 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (b x ((L y z x)*(z*x))) = ((T z x)*(T y (x*z))) :=
  (Eq.trans (e21102 x y z) (congrArg (fun j : X => ((T z x)*j)) (e21039 y z x)))
theorem e21104 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (b x y) = ((T z x)*(T u (x*z))) → ((L u z x)*(z*x)) = y :=
  fun h1 => (e12576 x ((L u z x)*(z*x)) y (Eq.trans (e21103 x u z) (Eq.symm h1)))
theorem e21105 [Twice X] (x y z : X) : (b x ((K y z)*x)) = (K y z) :=
  (e12526 (b x ((K y z)*x)) (T (K y z) x) (K y z) (Eq.symm (e13 (K y z) x)) (e21013 y z x))
theorem e21106 [Twice X] (x y z u : X) : ((K x y)*z) = (u*(K x y)) → u = z :=
  fun h1 => (e698 u z ((K x y)*z) (Eq.trans (congrArg (fun j : X => (u*j)) (e21105 z x y)) (Eq.symm h1)))
theorem e21107 [Identities X] [Twice X] (x y z u : X) : ((K x y)*z) = u → (u*(K y x)) = z :=
  fun h1 => (e21106 x y z (u*(K y x)) (Eq.trans h1 (Eq.symm (e2474 u y x))))
theorem e21108 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (x*(K y z)) u) = ((T x u)*(K y z)) :=
  (Eq.symm (e21107 z y (T (x*(K y z)) u) (T x u) (e21083 z y x u)))
theorem e21109 (x y z : X) : (x*(y*(T z y))) = (x*(z*y)) :=
  (e636 (y*(T z y)) (z*y) x (e23 y z))
theorem e21110 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((L x y (K z u))*((K z u)*y)) = ((K z u)*(y*(T x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z u)*(y*j))) (e21041 x z u y))) (e3085 (K z u) y x)))
theorem e21111 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((L x y (K z u))*((K z u)*y)) = ((K z u)*(x*y)) :=
  (Eq.symm (e12439 ((K z u)*(x*y)) ((K z u)*(y*(T x y))) ((L x y (K z u))*((K z u)*y)) (Eq.symm (e21109 (K z u) y x)) (e21110 x y z u)))
theorem e21112 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((L x y (K z u))*(y*(K z u))) = ((K z u)*(x*y)) :=
  (e21016 (L x y (K z u)) z u y ((K z u)*(x*y)) (e21111 x y z u))
theorem e21113 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((K x y)*(x*z)) = (x*(z*(K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*(K x y)))) (e2891 x z y))) (e21112 x z x y)))
theorem e21114 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (b x ((T x y)*z)) = (z*(K x y)) :=
  (e12977 ((T x y)*z) ((K x y)*(x*z)) x (z*(K x y)) (Eq.symm (e2577 x y z)) (Eq.symm (e21113 x y z)))
theorem e21115 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (x*(y*(K x z))) = u → ((T x z)*y) = u :=
  fun h1 => (Eq.symm (e12452 x ((T x z)*y) u (Eq.trans (congrArg (fun j : X => (x*j)) (e21114 x z y)) h1)))
theorem e21116 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (x*(T (y*(K x z)) u)) = w → ((T x z)*(T y u)) = w :=
  fun h1 => (e21115 x (T y u) z w (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e21108 y x z u))) h1))
theorem e21117 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (x*(K y (b z u))) (y*(b u z))) = ((b z u)*(T (s x (b z u)) y)) :=
  (Eq.symm (e12526 ((b z u)*(T (s x (b z u)) y)) (T (x*(K y (b z u))) (b (b z u) y)) (T (x*(K y (b z u))) (y*(b u z))) (Eq.symm (e21069 x y (b z u))) (e21091 (x*(K y (b z u))) z u y)))
theorem e21118 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T (x*(K y z)) (y*(b z y))) = ((b y z)*(T (s x (b y z)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) (y*(b z y)))) (e12514 y z))) (e21117 x y y z))
theorem e21119 [FlexibleAll X] (x y z : X) : (x*(s (T y x) x)) = z → y = z :=
  fun h1 => (e12609 x y z (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e12875 y x))) h1))
theorem e21120 [Identities X] [FlexibleAll X] (x y z : X) : (T (T x y) (b y (1:X))) = z → x = z :=
  fun h1 => (e21119 y x z (Eq.trans (Eq.symm (e13233 (T x y) y)) h1))
theorem e21121 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (b y (1:X))) = z → (y*x) = z :=
  fun h1 => (e21120 (y*x) y z (Eq.trans (congrArg (fun j : X => (T j (b y (1:X)))) (e12464 y x)) h1))
theorem e21122 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*(b y z)) (b z y)) = ((b y z)*x) :=
  (Eq.symm (e21121 x (b y z) (T (x*(b y z)) (b z y)) (e2628 (x*(b y z)) y z)))
theorem e21123 [Identities X] [FlexibleAll X] (x y z : X) : (s ((b x y)*z) (b y x)) = (b (b y x) (z*(b x y))) :=
  (e12962 ((b x y)*z) (T (z*(b x y)) (b y x)) (b (b y x) (z*(b x y))) (b y x) (Eq.symm (e21122 z x y)) (Eq.symm (e12473 (z*(b x y)) (b y x))))
theorem e21124 [Identities X] (x y z u : X) : (((b x (s y z))*x)*z) = u → (z*((b x (b z y))*x)) = u :=
  fun h1 => (Eq.symm (e12469 (z*((b x (b z y))*x)) z u (Eq.trans (congrArg (fun j : X => (j*z)) (e6042 z x y)) h1)))
theorem e21125 [Identities X] (x y z : X) : (((b x (s (x*y) z))*x)*z) = (x*(z*(T (b z y) x))) :=
  (e12526 (((b x (s (x*y) z))*x)*z) ((x*z)*(T (b (x*z) (x*y)) x)) (x*(z*(T (b z y) x))) (Eq.symm (e1189 x z (x*y))) (e257 x z y x))
theorem e21126 [Identities X] (x y z : X) : (x*((b y (b x (y*z)))*y)) = (y*(x*(T (b x z) y))) :=
  (e21124 y (y*z) x (y*(x*(T (b x z) y))) (e21125 y z x))
theorem e21127 [Identities X] [FlexibleAll X] (x y z : X) : (x*(T (b x (y*z)) y)) = (y*(x*(T (b x z) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e12473 (b x (y*z)) y)))) (e21126 x y z))
theorem e21128 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(y*(T (b y z) x))) = (y*u) → (T (b y (x*z)) x) = u :=
  fun h1 => (e24 y (T (b y (x*z)) x) u (Eq.trans (e21127 y x z) h1))
theorem e21129 [Identities X] [FlexibleAll X] (x y z : X) : ((b x y)*((L (b (b x y) (1:X)) (b x y) x)*z)) = ((b y x)*((b x y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((b x y)*z))) (e164 x y))) (e18832 (b x y) (b x y) x z)))
theorem e21130 [Identities X] [FlexibleAll X] (x y z : X) : ((b x y)*((b y x)*z)) = ((b y x)*((b x y)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*(j*z))) (e164 x y))) (e21129 x y z))
theorem e21131 [Identities X] [FlexibleAll X] (x y z : X) : (T (b (b x y) ((b y x)*z)) (b y x)) = ((b y x)*(T (b (b x y) z) (b y x))) :=
  (e21128 (b y x) (b x y) z ((b y x)*(T (b (b x y) z) (b y x))) (e21130 y x (T (b (b x y) z) (b y x))))
theorem e21132 [Identities X] [FlexibleAll X] (x y z : X) : ((b x y)*(T (b (b y x) z) (b x y))) = (s ((b x y)*z) (b y x)) :=
  (e12526 ((b x y)*(T (b (b y x) z) (b x y))) (T (b (b y x) ((b x y)*z)) (b x y)) (s ((b x y)*z) (b y x)) (Eq.symm (e21131 y x z)) (e17940 y x ((b x y)*z)))
theorem e21133 [Identities X] [FlexibleAll X] (x y z : X) : ((b x y)*(T (b (b y x) z) (b x y))) = (b (b y x) (z*(b x y))) :=
  (Eq.symm (e12439 (b (b y x) (z*(b x y))) (s ((b x y)*z) (b y x)) ((b x y)*(T (b (b y x) z) (b x y))) (Eq.symm (e21123 x y z)) (e21132 x y z)))
theorem e21134 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x y) (z*(b y x))) = ((b y x)*(s z (b x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y x)*j)) (e17940 x y z))) (e21133 y x z)))
theorem e21135 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (x*y))*(s z (b (x*y) x))) = (b (b (x*y) x) (z*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (x*y) x) (z*j))) (e9 x y))) (e21134 (x*y) x z)))
theorem e21136 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (x*y))*(s z (b (x*y) x))) = (b (b x (s x y)) (z*y)) :=
  (Eq.trans (e21135 x y z) (congrArg (fun j : X => (b j (z*y))) (e12760 x y)))
theorem e21137 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (s x y)) (z*y)) = (y*(s z (b (x*y) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s z (b (x*y) x)))) (e9 x y))) (e21136 x y z)))
theorem e21138 [Identities X] [FlexibleAll X] (x y z : X) : (b (b x (s x y)) (z*y)) = (y*(s z (b x (s x y)))) :=
  (Eq.trans (e21137 x y z) (congrArg (fun j : X => (y*(s z j))) (e12760 x y)))
theorem e21139 [Identities X] (x y z u w : X) : ((x*(T (b x y) z))*u) = (x*w) → (u*(T (b u (b x (y*u))) z)) = w :=
  fun h1 => (e24 x (u*(T (b u (b x (y*u))) z)) w (Eq.trans (e361 x u y z) h1))
theorem e21140 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*((s x (x*y))*z)) = ((b (x*y) x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((s x (x*y))*z))) (e12907 x y))) (e17722 x (x*y) z))
theorem e21141 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*((s x (x*y))*z)) = ((b x (s x y))*z) :=
  (Eq.trans (e21140 x y z) (congrArg (fun j : X => (j*z)) (e12760 x y)))
theorem e21142 [Identities X] [FlexibleAll X] (x y : X) : (T (x*y) (b x (1:X))) = (x*(T y (b x (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e12473 y (b x (1:X)))))) (e2075 x y)))
theorem e21143 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*((s x (x*y))*(T z (b (b x (s x y)) (1:X))))) = (T ((b x (s x y))*z) (b (b x (s x y)) (1:X))) :=
  (Eq.symm (e12439 (T ((b x (s x y))*z) (b (b x (s x y)) (1:X))) ((b x (s x y))*(T z (b (b x (s x y)) (1:X)))) ((K x y)*((s x (x*y))*(T z (b (b x (s x y)) (1:X))))) (e21142 (b x (s x y)) z) (e21141 x y (T z (b (b x (s x y)) (1:X))))))
theorem e21144 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*((s x (x*y))*(T z (b (s x y) x)))) = (T ((b x (s x y))*z) (b (b x (s x y)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*((s x (x*y))*j))) (e2628 z x (s x y)))) (e21143 x y z))
theorem e21145 [Identities X] [FlexibleAll X] (x y z : X) : (T ((b x (s x y))*z) (b (b x (s x y)) (1:X))) = ((K x y)*((s x (x*y))*(T z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*((s x (x*y))*(T z j)))) (e97 x y))) (e21144 x y z)))
theorem e21146 [Identities X] [FlexibleAll X] (x y z : X) : (T ((b x (s x y))*z) (b (b x (s x y)) (1:X))) = ((b x (s x y))*(T z y)) :=
  (Eq.symm (e12439 ((b x (s x y))*(T z y)) ((K x y)*((s x (x*y))*(T z y))) (T ((b x (s x y))*z) (b (b x (s x y)) (1:X))) (Eq.symm (e21141 x y (T z y))) (e21145 x y z)))
theorem e21147 [Identities X] [FlexibleAll X] (x y z : X) : (T ((b x (s x y))*z) (b (s x y) x)) = ((b x (s x y))*(T z y)) :=
  (e17093 ((b x (s x y))*z) x (s x y) ((b x (s x y))*(T z y)) (e21146 x y z))
theorem e21148 [Identities X] [FlexibleAll X] (x y z : X) : (T ((b x (s x y))*z) y) = ((b x (s x y))*(T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((b x (s x y))*z) j)) (e97 x y))) (e21147 x y z))
theorem e21149 (x y z u : X) : (x*(y*(T z y))) = u → (x*(z*y)) = u :=
  fun h1 => (e12527 x y (z*y) u (Eq.trans (congrArg (fun j : X => (x*(y*j))) (Eq.symm (e13 z y))) h1))
theorem e21150 [Identities X] [FlexibleAll X] (x y z : X) : (x*((b y (s y x))*(T z x))) = ((b y (s y x))*(z*x)) :=
  (Eq.symm (e21149 (b y (s y x)) x z (x*((b y (s y x))*(T z x))) (e18692 y x (T z x))))
theorem e21151 [Identities X] [FlexibleAll X] (x y z : X) : (x*(T ((b y (s y x))*z) x)) = ((b y (s y x))*(z*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e21148 y x z)))) (e21150 x y z))
theorem e21152 [Identities X] [FlexibleAll X] (x y z : X) : (((b x (s x y))*z)*y) = ((b x (s x y))*(z*y)) :=
  (e12580 y ((b x (s x y))*z) ((b x (s x y))*(z*y)) (e21151 y x z))
theorem e21153 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(T (b x (b (b y (s y x)) (z*x))) u)) = ((T (b (b y (s y x)) z) u)*x) :=
  (e21139 (b y (s y x)) z u x ((T (b (b y (s y x)) z) u)*x) (e21152 y x (T (b (b y (s y x)) z) u)))
theorem e21154 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(T (b x (x*(s y (b z (s z x))))) u)) = ((T (b (b z (s z x)) y) u)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T (b x j) u))) (e21138 z x y))) (e21153 x z y u))
theorem e21155 [Identities X] [FlexibleAll X] (x y z u : X) : ((T (b (b x (s x y)) z) u)*y) = (y*(T (s z (b x (s x y))) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(T j u))) (e9 y (s z (b x (s x y)))))) (e21154 y z x u)))
theorem e21156 [Identities X] (x y z u : X) : (((s x y)*(T (b (s x y) z) u))*y) = (x*(T (b x (z*y)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e100 z (s x y) u))) (e753 z x y u))
theorem e21157 [Identities X] [FlexibleAll X] (x y z : X) : ((b x y)*(T (b (b x y) z) x)) = (y*(T (b y z) x)) :=
  (Eq.symm (e12425 x (y*(T (b y z) x)) (y*(T (b y (x*z)) x)) ((b x y)*(T (b (b x y) z) x)) (Eq.symm (e21127 y x z)) (e253 x y z x)))
theorem e21158 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (s x y))*((T (b (b x (s x y)) z) x)*y)) = (((s x y)*(T (b (s x y) z) x))*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*y)) (e21157 x (s x y) z))) (e21152 x y (T (b (b x (s x y)) z) x))))
theorem e21159 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (s x y))*((T (b (b x (s x y)) z) x)*y)) = (x*(T (b x (z*y)) x)) :=
  (Eq.symm (e12439 (x*(T (b x (z*y)) x)) (((s x y)*(T (b (s x y) z) x))*y) ((b x (s x y))*((T (b (b x (s x y)) z) x)*y)) (Eq.symm (e21156 x y z x)) (e21158 x y z)))
theorem e21160 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (s x y))*((T (b (b x (s x y)) z) x)*y)) = ((b x (z*y))*x) :=
  (Eq.symm (e12439 ((b x (z*y))*x) (x*(T (b x (z*y)) x)) ((b x (s x y))*((T (b (b x (s x y)) z) x)*y)) (Eq.symm (e23 x (b x (z*y)))) (e21159 x y z)))
theorem e21161 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (s x y))*((T (b (b x (s x y)) z) x)*y)) = (T (z*y) x) :=
  (Eq.symm (e12439 (T (z*y) x) ((b x (z*y))*x) ((b x (s x y))*((T (b (b x (s x y)) z) x)*y)) (e12473 (z*y) x) (e21160 x y z)))
theorem e21162 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (s x y))*(y*(T (s z (b x (s x y))) x))) = (T (z*y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (s x y))*j)) (e21155 x y z x))) (e21161 x y z))
theorem e21163 [Identities X] [FlexibleAll X] (x y z : X) : (x*((b y (s y x))*(T (s z (b y (s y x))) y))) = (T (z*x) y) :=
  (e12526 (x*((b y (s y x))*(T (s z (b y (s y x))) y))) ((b y (s y x))*(x*(T (s z (b y (s y x))) y))) (T (z*x) y) (Eq.symm (e18692 y x (T (s z (b y (s y x))) y))) (e21162 y x z))
theorem e21164 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (x*(T (y*(K z (s z x))) (z*(b (s z x) z)))) = (T (y*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e21118 y z (s z x))))) (e21163 x z y))
theorem e21165 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (x*(T (y*(K z (b x z))) (z*(b (s z x) z)))) = (T (y*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T (y*j) (z*(b (s z x) z))))) (e3150 z x))) (e21164 x y z))
theorem e21166 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (x*(T (y*(K x z)) (z*(b (s z x) z)))) = (T (y*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T (y*j) (z*(b (s z x) z))))) (e12562 z x))) (e21165 x y z))
theorem e21167 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (x*(T (y*(K x z)) (z*x))) = (T (y*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(T (y*(K x z)) (z*j)))) (e97 z x))) (e21166 x y z))
theorem e21168 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((T x y)*(T z (y*x))) = (T (z*x) y) :=
  (e21116 x z y (y*x) (T (z*x) y) (e21167 x z y))
theorem e21169 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((T x y)*(T z (y*x))) = (b y ((z*x)*y)) :=
  (Eq.symm (e12439 (b y ((z*x)*y)) (T (z*x) y) ((T x y)*(T z (y*x))) (Eq.symm (e13 (z*x) y)) (e21168 x y z)))
theorem e21170 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((L x y z)*(y*z)) = ((x*y)*z) :=
  (e21104 z ((x*y)*z) y x (Eq.symm (e21169 y z x)))
theorem e21171 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (R x y z) = (L x y z) :=
  (e12612 (R x y z) (y*z) ((x*y)*z) (L x y z) (e72 x y z) (e21170 x y z))
theorem e21172 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((L x y z)*(z*y)) = ((x*y)*(T z y)) :=
  (e21071 (L x y z) (R x y z) ((x*y)*(T z y)) (z*y) (Eq.symm (e21171 x y z)) (Eq.symm (e14369 x y z)))
theorem e21173 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (x*(y*(T z (x*y)))) = ((z*y)*(T x y)) :=
  (e21099 z y x ((z*y)*(T x y)) (e21172 z y x))
theorem e21174 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (((b x (b y z))*x)*(T y x)) = (T z (y*x)) :=
  (Eq.symm (e21098 y x z (((b x (b y z))*x)*(T y x)) (e21173 y x (b x (b y z)))))
theorem e21175 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : ((T (b x y) z)*(T x z)) = (T y (x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T x z))) (Eq.symm (e12473 (b x y) z)))) (e21174 z x y))
theorem e21176 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((T (b (b x y) z) ((b y x)*u))*(T (b x y) ((b y x)*u))) = (T z u) :=
  (Eq.symm (e12439 (T z u) (T z ((b x y)*((b y x)*u))) ((T (b (b x y) z) ((b y x)*u))*(T (b x y) ((b y x)*u))) (Eq.symm (e21093 z x y u)) (e21175 (b x y) z ((b y x)*u))))
theorem e21177 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((T (b (b x y) z) (u*(b y x)))*(T (b x y) ((b y x)*u))) = (T z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b x y) ((b y x)*u)))) (e21039 (b (b x y) z) (b y x) u))) (e21176 x y z u))
theorem e21178 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((T (b (b x y) z) (u*(b y x)))*(T (b x y) u)) = (T z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b (b x y) z) (u*(b y x)))*j)) (e21037 x y u))) (e21177 x y z u))
theorem e21179 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s (T (T x y) z) u) w) (v5*(b (T (T (T x (b u (1:X))) y) z) u)))*(T (b u (T (T (T x (b u (1:X))) y) z)) v5)) = (T w v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b j w) (v5*(b (T (T (T x (b u (1:X))) y) z) u)))*(T (b u (T (T (T x (b u (1:X))) y) z)) v5))) (e21011 u x y z))) (e21178 u (T (T (T x (b u (1:X))) y) z) w v5))
theorem e21180 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s (T (T x y) z) u) w) (v5*(s u (T (T x y) z))))*(T (b u (T (T (T x (b u (1:X))) y) z)) v5)) = (T w v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b (s (T (T x y) z) u) w) (v5*j))*(T (b u (T (T (T x (b u (1:X))) y) z)) v5))) (e21035 x u y z))) (e21179 x y z u w v5))
theorem e21181 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s (T (T x y) z) u) w) (v5*(b (T (T x y) z) u)))*(T (b u (T (T (T x (b u (1:X))) y) z)) v5)) = (T w v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b u (T (T (T x (b u (1:X))) y) z)) v5))) (e21034 (b (s (T (T x y) z) u) w) v5 u (T (T x y) z)))) (e21180 x y z u w v5))
theorem e21182 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s (T (T x y) z) u) w) (v5*(b (T x y) u)))*(T (b u (T (T (T x (b u (1:X))) y) z)) v5)) = (T w v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b u (T (T (T x (b u (1:X))) y) z)) v5))) (e21033 (b (s (T (T x y) z) u) w) v5 (T x y) z u))) (e21181 x y z u w v5))
theorem e21183 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s (T (T x y) z) u) w) (v5*(b x u)))*(T (b u (T (T (T x (b u (1:X))) y) z)) v5)) = (T w v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (b u (T (T (T x (b u (1:X))) y) z)) v5))) (e21033 (b (s (T (T x y) z) u) w) v5 x y u))) (e21182 x y z u w v5))
theorem e21184 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (s (T (T x y) z) u) w) (v5*(b x u)))*(T (s (T (T x y) z) u) v5)) = (T w v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T (b (s (T (T x y) z) u) w) (v5*(b x u)))*(T j v5))) (e21011 u x y z))) (e21183 x y z u w v5))
theorem e21185 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T ((T x y)*z) x) = u → (z*(T x y)) = u :=
  fun h1 => (e12581 (T x y) z u (Eq.trans (e21042 ((T x y)*z) x y) h1))
theorem e21186 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (T (T y z) u)) = (T x y) :=
  (Eq.symm (e12439 (T x y) (T x (T y z)) (T x (T (T y z) u)) (Eq.symm (e21042 x y z)) (e21042 x (T y z) u)))
theorem e21187 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (T (b y z) u)) = (T x (s z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T j u))) (e43 z y))) (e21186 x (s z y) y u))
theorem e21188 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T x (s y z)) = u → (T x (b z y)) = u :=
  fun h1 => (e21044 x (b z y) (1:X) u (Eq.trans (e21187 x z y (1:X)) h1))
theorem e21189 [Identities X] (x y z : X) : (K (T (s x y) x) z) = (K (b y x) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j x) z)) (e97 x y))) (e2515 (s x y) x z)))
theorem e21190 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (K (s x y) z) = (K (b y x) z) :=
  (Eq.symm (e12526 (K (b y x) z) (K (T (s x y) x) z) (K (s x y) z) (Eq.symm (e21189 x y z)) (e21075 (s x y) x z)))
theorem e21191 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((s x y)*(z*(K (b y x) u))) = ((T (s x y) u)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*(z*j))) (e21190 x y u))) (e21018 (s x y) z u))
theorem e21192 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((K x y)*((s x y)*(z*(K (b y x) u)))) = ((T (b y x) u)*z) :=
  (Eq.symm (e12439 ((T (b y x) u)*z) ((b y x)*(z*(K (b y x) u))) ((K x y)*((s x y)*(z*(K (b y x) u)))) (Eq.symm (e21018 (b y x) z u)) (e17722 x y (z*(K (b y x) u)))))
theorem e21193 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((K x y)*((T (s x y) z)*u)) = ((T (b y x) z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e21191 x y u z))) (e21192 x y u z))
theorem e21194 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((K x y)*((T (b x y) z)*u)) = ((T (s y x) z)*u) :=
  (e2616 y x ((T (s y x) z)*u) ((T (b x y) z)*u) (e21193 y x z u))
theorem e21195 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((K x y)*((T (s x y) z)*u)) = w → ((T (b y x) z)*u) = w :=
  fun h1 => (Eq.symm (e12453 x y ((T (b y x) z)*u) w (Eq.trans (congrArg (fun j : X => ((K x y)*j)) (e21194 y x z u)) h1)))
theorem e21196 [Twice X] (x y z u : X) : ((K x y)*z) = u → (z*(K x y)) = u :=
  fun h1 => (Eq.symm (e12452 (K x y) (z*(K x y)) u (Eq.trans (congrArg (fun j : X => ((K x y)*j)) (e21015 x y z)) h1)))
theorem e21197 [Identities X] [Twice X] (x y z : X) : ((x*y)*(K x z)) = ((T x z)*y) :=
  (e21196 x z (x*y) ((T x z)*y) (e2577 x z y))
theorem e21198 [Identities X] [Twice X] (x y z : X) : ((T x y)*(b x z)) = (z*(K x y)) :=
  (Eq.symm (e13711 x z (K x y) ((T x y)*(b x z)) (e21197 x (b x z) y)))
theorem e21199 [Identities X] [Twice X] (x y z u : X) : ((x*(K y z))*(K (b y x) u)) = ((T y z)*(T (b y x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b y x) u))) (e21198 y z x))) (e2442 (T y z) (b y x) u))
theorem e21200 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : ((x*(K y z))*(K u (b x y))) = ((T y z)*(T (b y x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*j)) (e12525 y x u))) (e21199 x y z u))
theorem e21201 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (x*((K y z)*(K u (b x y)))) = ((T y z)*(T (b y x) u)) :=
  (Eq.symm (e12526 ((T y z)*(T (b y x) u)) ((x*(K y z))*(K u (b x y))) (x*((K y z)*(K u (b x y)))) (Eq.symm (e21200 x y z u)) (e14104 x y z u (b x y))))
theorem e21202 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((K x y)*((T (s x y) z)*(T (b (b y x) u) w))) = (u*((K (b y x) z)*(K w (b u (b y x))))) :=
  (e12439 ((K x y)*((T (s x y) z)*(T (b (b y x) u) w))) ((T (b y x) z)*(T (b (b y x) u) w)) (u*((K (b y x) z)*(K w (b u (b y x))))) (e21193 x y z (T (b (b y x) u) w)) (e21201 u (b y x) z w))
theorem e21203 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((K x y)*((T (s x y) z)*(T (b (b y x) u) w))) = (u*((K z (b x y))*(K w (b u (b y x))))) :=
  (Eq.trans (e21202 x y z u w) (congrArg (fun j : X => (u*(j*(K w (b u (b y x)))))) (e12525 y x z)))
theorem e21204 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((K x y)*((T (b x y) z)*u)) = w → ((T (s y x) z)*u) = w :=
  fun h1 => (Eq.symm (e12453 x y ((T (s y x) z)*u) w (Eq.trans (congrArg (fun j : X => ((K x y)*j)) (e21193 y x z u)) h1)))
theorem e21205 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (K x (y*(K z u))) = (b x (T x y)) :=
  (Eq.trans (e2348 x (y*(K z u))) (congrArg (fun j : X => (b x j)) (e21030 x y z u)))
theorem e21206 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (K x (y*(K z u))) = (K x y) :=
  (Eq.symm (e12439 (K x y) (b x (T x y)) (K x (y*(K z u))) (e2348 x y) (e21205 x y z u)))
theorem e21207 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (K x (b y (T z u))) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4775 y z u))) (e21206 x (b y z) (b (b (b y z) (b y (1:X))) (1:X)) u))
theorem e21208 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (K x (b y (s z u))) = (K x (b y (b u z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e43 z u))) (e21207 x y (s z u) u)))
theorem e21209 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (T (K x y) z) = (K (T x u) y) :=
  (e12439 (T (K x y) z) (K x y) (K (T x u) y) (e21013 x y z) (e21075 x u y))
theorem e21210 (x : X) : (T x (1:X)) = (x*(1:X)) :=
  (Eq.trans (e13 x (1:X)) (e10 (x*(1:X))))
theorem e21211 (x y : X) : (x*(1:X)) = y → y = x :=
  fun h1 => (e18 y (1:X) x (Eq.trans (e11 y) (Eq.symm h1)))
theorem e21212 (x y : X) : (T x (1:X)) = y → y = x :=
  fun h1 => (e21211 x y (Eq.trans (Eq.symm (e21210 x)) h1))
theorem e21213 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (K (T x y) z) = u → (K x z) = u :=
  fun h1 => (Eq.symm (e21212 (K x z) u (Eq.trans (e21209 x z (1:X) y) h1)))
theorem e21214 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (K (b x y) z) = u → (K (s y x) z) = u :=
  fun h1 => (e21213 (s y x) x z u (Eq.trans (congrArg (fun j : X => (K j z)) (e43 y x)) h1))
theorem e21215 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (K (s x y) z) = (K z (b x y)) :=
  (e21214 y x z (K z (b x y)) (e12525 y x z))
theorem e21216 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((K x y)*((T (b x y) z)*(T (b (s y x) u) w))) = (u*((K (s y x) z)*(K w (b u (s y x))))) :=
  (e12439 ((K x y)*((T (b x y) z)*(T (b (s y x) u) w))) ((T (s y x) z)*(T (b (s y x) u) w)) (u*((K (s y x) z)*(K w (b u (s y x))))) (e21194 x y z (T (b (s y x) u) w)) (e21201 u (s y x) z w))
theorem e21217 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((K x y)*((T (b x y) z)*(T (b (s y x) u) w))) = (u*((K z (b y x))*(K w (b u (s y x))))) :=
  (Eq.trans (e21216 x y z u w) (congrArg (fun j : X => (u*(j*(K w (b u (s y x)))))) (e21215 y x z)))
theorem e21218 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((K x y)*((T (b x y) z)*(T (b (s y x) u) w))) = (u*((K z (b y x))*(K w (b u (b x y))))) :=
  (Eq.trans (e21217 x y z u w) (congrArg (fun j : X => (u*((K z (b y x))*j))) (e21208 w u y x)))
theorem e21219 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (x*((K y (b z u))*(K w (b x (b u z))))) = ((T (s z u) y)*(T (b (s z u) x) w)) :=
  (Eq.symm (e21204 u z y (T (b (s z u) x) w) (x*((K y (b z u))*(K w (b x (b u z))))) (e21218 u z y x w)))
theorem e21220 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((K x y)*((T (s x y) z)*(T (b (b y x) u) w))) = ((T (s x y) z)*(T (b (s x y) u) w)) :=
  (e12526 ((K x y)*((T (s x y) z)*(T (b (b y x) u) w))) (u*((K z (b x y))*(K w (b u (b y x))))) ((T (s x y) z)*(T (b (s x y) u) w)) (e21203 x y z u w) (e21219 u z x y w))
theorem e21221 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((T (s x y) z)*(T (b (s x y) u) w)) = ((T (b y x) z)*(T (b (b y x) u) w)) :=
  (Eq.symm (e21195 x y z (T (b (b y x) u) w) ((T (s x y) z)*(T (b (s x y) u) w)) (e21220 x y z u w)))
theorem e21222 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (T ((T x y)*z) x) = (z*(T x y)) :=
  (Eq.symm (e12581 (T x y) z (T ((T x y)*z) x) (e21042 ((T x y)*z) x y)))
theorem e21223 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T ((T (b x y) z)*(T (b (b x y) u) w)) (s y x)) = ((T (b (s y x) u) w)*(T (s y x) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (s y x))) (e21221 y x z u w))) (e21222 (s y x) z (T (b (s y x) u) w)))
theorem e21224 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (T ((T (b x y) z)*(T (b (b x y) u) w)) (b x y)) = ((T (b (s y x) u) w)*(T (s y x) z)) :=
  (e21188 ((T (b x y) z)*(T (b (b x y) u) w)) y x ((T (b (s y x) u) w)*(T (s y x) z)) (e21223 x y z u w))
theorem e21225 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : ((T (b (s x y) z) u)*(T (s x y) w)) = ((T (b (b y x) z) u)*(T (b y x) w)) :=
  (Eq.symm (e21185 (b y x) w (T (b (b y x) z) u) ((T (b (s x y) z) u)*(T (s x y) w)) (e21224 y x w z u)))
theorem e21226 [Identities X] [FlexibleAll X] [Twice X] (x y z u w v5 : X) : ((T (b (b x (T (T y z) u)) w) (v5*(b y x)))*(T (b x (T (T y z) u)) v5)) = (T w v5) :=
  (Eq.symm (e12526 (T w v5) ((T (b (s (T (T y z) u) x) w) (v5*(b y x)))*(T (s (T (T y z) u) x) v5)) ((T (b (b x (T (T y z) u)) w) (v5*(b y x)))*(T (b x (T (T y z) u)) v5)) (Eq.symm (e21184 y z u x w v5)) (e21225 (T (T y z) u) x w (v5*(b y x)) v5)))
theorem e21227 [Identities X] [FlexibleAll X] (x y : X) : (x*(T (b x y) y)) = ((b x y)*x) :=
  (Eq.symm (e12439 ((b x y)*x) (T y x) (x*(T (b x y) y)) (Eq.symm (e12473 y x)) (e12462 x y)))
theorem e21228 [Identities X] [FlexibleAll X] (x y z : X) : (x*(T (b x y) y)) = z → (T y x) = z :=
  fun h1 => (e13613 x y z (Eq.trans (Eq.symm (e21227 x y)) h1))
theorem e21229 [Identities X] [FlexibleAll X] (x y z : X) : (x*(y*(T (b y (b x z)) z))) = (T z (x*y)) :=
  (Eq.symm (e21228 (x*y) z (x*(y*(T (b y (b x z)) z))) (e357 x y z z)))
theorem e21230 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(T ((a y y z)*(b (a y y z) (b x u))) u)) = (T u (x*(a y y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e20761 y z (b (a y y z) (b x u)) u)))) (e21229 x (a y y z) u))
theorem e21231 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (y*(a z z u))) = (y*(T (b y x) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*(T j x))) (e3 (a z z u) (b y x)))) (e21230 y z u x)))
theorem e21232 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (y*(a z z u))) = (T x y) :=
  (Eq.symm (e12439 (T x y) (y*(T (b y x) x)) (T x (y*(a z z u))) (Eq.symm (e12462 y x)) (e21231 x y z u)))
theorem e21233 [Identities X] [FlexibleAll X] (x y z : X) : (T x ((y*y)*z)) = (T x (y*(y*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e4587 y y z))) (e21232 x (y*(y*z)) y z))
theorem e21234 (x y z : X) : (L (b (b x (1:X)) y) (b x (1:X)) x) = z → (x*y) = z :=
  fun h1 => (e12527 x (b x (1:X)) y z (Eq.trans (e246 x (b (b x (1:X)) y)) h1))
theorem e21235 [Identities X] [FlexibleAll X] (x y z : X) : (L (x*y) (b x (1:X)) x) = z → (x*(L y x (b x (1:X)))) = z :=
  fun h1 => (e21234 x (L y x (b x (1:X))) z (Eq.trans (congrArg (fun j : X => (L j (b x (1:X)) x)) (e12778 x y)) h1))
theorem e21236 [Identities X] [FlexibleAll X] (x y z : X) : (L (x*y) x (b x (1:X))) = z → (x*(L y x (b x (1:X)))) = z :=
  fun h1 => (e21235 x y z (Eq.trans (e16716 (x*y) x) h1))
theorem e21237 [Identities X] [FlexibleAll X] (x y z : X) : (s x (L y z (s x z))) = ((s x (z*y))*z) :=
  (e21049 (L y z (s x z)) (b x ((s x z)*(z*y))) ((s x (z*y))*z) x (Eq.symm (e3768 x z y)) (e20964 x (z*y) z))
theorem e21238 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) ((s (x*y) (L z y x))*z)) = (b (s (x*(y*z)) z) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*y))) (e5354 x y z))) (e20964 (x*y) z (L z y x))))
theorem e21239 [Identities X] [FlexibleAll X] (x y z : X) : (b x ((s ((s x y)*y) (L z y (s x y)))*z)) = (b (s ((s x y)*(y*z)) z) ((s x y)*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((s ((s x y)*y) (L z y (s x y)))*z))) (e17 x y))) (e21238 (s x y) y z))
theorem e21240 [Identities X] [FlexibleAll X] (x y z : X) : (b (s ((s x y)*(y*z)) z) ((s x y)*y)) = (b x ((s x (L z y (s x y)))*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((s j (L z y (s x y)))*z))) (e17 x y))) (e21239 x y z)))
theorem e21241 [Identities X] [FlexibleAll X] (x y z : X) : (b (s ((s x y)*(y*z)) z) ((s x y)*y)) = (b x (((s x (y*z))*y)*z)) :=
  (Eq.trans (e21240 x y z) (congrArg (fun j : X => (b x (j*z))) (e21237 x z y)))
theorem e21242 [Identities X] (x y z : X) : ((x*y)*(R (b (x*y) z) x y)) = (((s z (x*y))*x)*y) :=
  (Eq.symm (e12681 (s z (x*y)) x y ((x*y)*(R (b (x*y) z) x y)) (e546 z (x*y) x y)))
theorem e21243 [Identities X] (x y z : X) : (b x ((y*z)*(R (b (y*z) x) y z))) = (a (b (y*z) x) y z) :=
  (e12977 ((y*z)*(R (b (y*z) x) y z)) (((y*z)*(b (y*z) x))*(a (b (y*z) x) y z)) x (a (b (y*z) x) y z) (Eq.symm (e10908 y z (b (y*z) x))) (Eq.symm (e1705 (y*z) x (a (b (y*z) x) y z))))
theorem e21244 [Identities X] (x y z : X) : (b x (((s x (y*z))*y)*z)) = (a (b (y*z) x) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e21242 y z x))) (e21243 x y z))
theorem e21245 [Identities X] [FlexibleAll X] (x y z : X) : (b (s ((s x y)*(y*z)) z) ((s x y)*y)) = (a (b (y*z) x) y z) :=
  (e12526 (b (s ((s x y)*(y*z)) z) ((s x y)*y)) (b x (((s x (y*z))*y)*z)) (a (b (y*z) x) y z) (e21241 x y z) (e21244 x y z))
theorem e21246 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (x*y) z) x y) = (a (s z x) x y) :=
  (e12439 (a (b (x*y) z) x y) (b (s ((s z x)*(x*y)) y) ((s z x)*x)) (a (s z x) x y) (Eq.symm (e21245 z x y)) (e17530 (s z x) x y))
theorem e21247 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (x*y) z) x y) = (a (b x z) x y) :=
  (e12526 (a (b (x*y) z) x y) (a (s z x) x y) (a (b x z) x y) (e21246 x y z) (e18909 z x y))
theorem e21248 [Identities X] (x y z : X) : (a (s x (y*z)) y z) = (a (b (y*z) x) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j y z)) (e2717 (y*z) x))) (e10907 (b (y*z) x) y z))
theorem e21249 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (x*y) (s (x*y) z)) x y) = (a (b (x*y) (b z (x*y))) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j x y)) (e13024 z (x*y)))) (e21248 (b z (x*y)) x y))
theorem e21250 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (s x y) (x*(R (b x (s x y)) z u))) = w → (y*(R (b y (1:X)) z u)) = w :=
  fun h1 => (Eq.symm (e12498 (s x y) (y*(R (b y (1:X)) z u)) w (Eq.trans (congrArg (fun j : X => (b (s x y) j)) (e20148 x y z u)) h1)))
theorem e21251 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (x*y) (s (x*y) z)) x y) = u → (z*(R (b z (1:X)) x y)) = u :=
  fun h1 => (e21250 (x*y) z x y u (Eq.trans (e21243 (s (x*y) z) x y) h1))
theorem e21252 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b (x*y) (b z (x*y))) x y) = u → (z*(R (b z (1:X)) x y)) = u :=
  fun h1 => (e21251 x y z u (Eq.trans (e21249 x y z) h1))
theorem e21253 [Identities X] [FlexibleAll X] (x y z u : X) : (a (b x (b y (x*z))) x z) = u → (y*(R (b y (1:X)) x z)) = u :=
  fun h1 => (e21252 x z y u (Eq.trans (e21247 x z (b y (x*z))) h1))
theorem e21254 [Identities X] [FlexibleAll X] (x y z : X) : (a (b (x*y) (b z (x*y))) x y) = (a (b x (s (x*y) z)) x y) :=
  (e12526 (a (b (x*y) (b z (x*y))) x y) (a (b (x*y) (s (x*y) z)) x y) (a (b x (s (x*y) z)) x y) (Eq.symm (e21249 x y z)) (e21247 x y (s (x*y) z)))
theorem e21255 [Identities X] (x y z : X) : (a (s (x*y) x) x z) = (b (y*((T x y)*z)) ((x*y)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*y)*z))) (e4573 x y z))) (e4594 (x*y) x z)))
theorem e21256 [Identities X] (x y z : X) : (a (s (x*y) x) x z) = (a y (T x y) z) :=
  (Eq.symm (e12439 (a y (T x y) z) (b (y*((T x y)*z)) ((x*y)*z)) (a (s (x*y) x) x z) (Eq.symm (e3394 y x z)) (e21255 x y z)))
theorem e21257 [Identities X] [FlexibleAll X] (x y z : X) : (a (T x (b y (1:X))) y z) = (a x (T y x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j y z)) (Eq.symm (e12481 x y)))) (e21256 y x z))
theorem e21258 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (T x y) (T y z) u) = (a x (T y z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j (T y z) u)) (e21042 x y z))) (e14869 x (T y z) u))
theorem e21259 [Identities X] (x y z u : X) : (a (T x y) (T y x) z) = u → (a x y z) = u :=
  fun h1 => (e13324 x y z u (Eq.trans (e5707 x y z) h1))
theorem e21260 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a x (T y x) z) = u → (a x y z) = u :=
  fun h1 => (e21259 x y z u (Eq.trans (e21258 x y x z) h1))
theorem e21261 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (T x (b y (1:X))) y z) = u → (a x y z) = u :=
  fun h1 => (e21260 x y z u (Eq.trans (Eq.symm (e21257 x y z)) h1))
theorem e21262 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (s x y) y z) = u → (a (b y x) y z) = u :=
  fun h1 => (e21261 (b y x) y z u (Eq.trans (congrArg (fun j : X => (a j y z)) (e12803 y x)) h1))
theorem e21263 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (b (x*y) z) x y) = u → (a (b x z) x y) = u :=
  fun h1 => (e21262 z x y u (Eq.trans (Eq.symm (e21246 x y z)) h1))
theorem e21264 [Identities X] [FlexibleAll X] [Twice X] (x y z u : X) : (a (b x (s (x*y) z)) x y) = u → (a (b x (b z (x*y))) x y) = u :=
  fun h1 => (e21263 x y (b z (x*y)) u (Eq.trans (e21254 x y z) h1))
theorem e21265 [Twice X] (x y z u : X) : (x*((K y z)*u)) = (x*(u*(K y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(u*j))) (e21105 u y z))) (e637 x u ((K y z)*u))))
theorem e21266 [Twice X] (x y z u w : X) : (b (x*(y*(z*(K u w)))) ((x*y)*((K u w)*z))) = (a x y (z*(K u w))) :=
  (Eq.symm (Eq.trans (e267 x y (z*(K u w))) (congrArg (fun j : X => (b (x*(y*(z*(K u w)))) j)) (Eq.symm (e21265 (x*y) u w z)))))
theorem e21267 [Identities X] [Twice X] (x y z : X) : (b (x*(y*(z*(K y x)))) ((y*x)*z)) = (a x y (z*(K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(z*(K y x)))) j)) (e4058 x y z))) (e21266 x y z y x))
theorem e21268 [Identities X] [Twice X] (x y z : X) : (b (x*((T y x)*z)) ((y*x)*z)) = (a x y (z*(K y x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) ((y*x)*z))) (e21018 y z x))) (e21267 x y z))
theorem e21269 [Identities X] [Twice X] (x y z : X) : (a x y (z*(K y x))) = (a x (T y x) z) :=
  (Eq.symm (e14853 x y z (a x y (z*(K y x))) (e21268 x y z)))
theorem e21270 [Identities X] [Twice X] (x y z : X) : (a x (T y x) (z*(K x y))) = (a x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e2474 z x y))) (e21269 x y (z*(K x y)))))
theorem e21271 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y (z*(K x y))) = (a x y z) :=
  (Eq.symm (e12526 (a x y z) (a x (T y x) (z*(K x y))) (a x y (z*(K x y))) (Eq.symm (e21270 x y z)) (e14871 x y (z*(K x y)))))
theorem e21272 [Identities X] [FlexibleAll X] (x y z : X) : (T (R (s x y) y z) (x*z)) = (b (y*z) (x*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*z))) (Eq.symm (e49 x y z)))) (e12746 (x*z) (y*z)))
theorem e21273 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (y*(z*u)) (K u (y*z))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (y*(z*u)) j)) (e17515 u y z))) (e12490 x (y*(z*u)) u))
theorem e21274 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (L (a x y z) (u*(w*v5)) (K v5 (u*w))) = (a x y (T z (x*y))) :=
  (e12439 (L (a x y z) (u*(w*v5)) (K v5 (u*w))) (a x y z) (a x y (T z (x*y))) (e21273 (a x y z) u w v5) (e17834 x y z))
theorem e21275 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (T z (x*y))) = u → (a x y z) = u :=
  fun h1 => (e12850 (a x y z) ((1:X)*((1:X)*(b ((1:X)*(1:X)) (1:X)))) ((1:X)*(1:X)) u (Eq.trans (e21274 x y z (1:X) (1:X) (b ((1:X)*(1:X)) (1:X))) h1))
theorem e21276 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (b (z*y) (x*y))) = u → (a x y (R (s x z) z y)) = u :=
  fun h1 => (e21275 x y (R (s x z) z y) u (Eq.trans (congrArg (fun j : X => (a x y j)) (e21272 x z y)) h1))
theorem e21277 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(b (y*x) (z*x))) (b z ((z*x)*(b (y*x) (z*x))))) = (a z x (R (s z y) y x)) :=
  (Eq.symm (e21276 z x y (b (x*(b (y*x) (z*x))) (b z ((z*x)*(b (y*x) (z*x))))) (e13206 z x (b (y*x) (z*x)))))
theorem e21278 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (R (s x z) z y)) = u → (a x y (b (z*y) (x*y))) = u :=
  fun h1 => (e14855 y (b (z*y) (x*y)) x u (Eq.trans (e21277 y z x) h1))
theorem e21279 [Identities X] [FlexibleAll X] (x y z : X) : ((x*y)*(b (z*y) (x*y))) = (x*(b z (x*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b z (x*y)))) (e15 x y))) (e21005 (x*y) y z)))
theorem e21280 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(b (y*x) (z*x))) (b z (z*(b y (z*x))))) = (a z x (R (s z y) y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(b (y*x) (z*x))) (b z j))) (e21279 z x y))) (e21277 x y z))
theorem e21281 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(b (y*x) (z*x))) (b y (z*x))) = (a z x (R (s z y) y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(b (y*x) (z*x))) j)) (e9 z (b y (z*x))))) (e21280 x y z))
theorem e21282 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(b (y*x) z)) (b y z)) = (a y x (b x z)) :=
  (e12526 (b (x*(b (y*x) z)) (b y z)) (a y x (b (y*x) z)) (a y x (b x z)) (e13207 x y z) (e20934 y x z))
theorem e21283 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (R (s x z) z y)) = (a z y (b y (x*y))) :=
  (e12526 (a x y (R (s x z) z y)) (b (y*(b (z*y) (x*y))) (b z (x*y))) (a z y (b y (x*y))) (Eq.symm (e21281 y z x)) (e21282 y z (x*y)))
theorem e21284 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (R (s x z) z y)) = (a z y (T x y)) :=
  (Eq.trans (e21283 x y z) (congrArg (fun j : X => (a z y j)) (Eq.symm (e13 x y))))
theorem e21285 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b (z*y) (x*y))) = (a z y (T x y)) :=
  (e21278 x y z (a z y (T x y)) (e21284 x y z))
theorem e21286 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b (z*y) (x*y))) = (a z y x) :=
  (Eq.symm (e12439 (a z y x) (a z y (T x y)) (a x y (b (z*y) (x*y))) (Eq.symm (e19175 z y x)) (e21285 x y z)))
theorem e21287 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b z (x*y))) = (a (s z y) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y (b j (x*y)))) (e17 z y))) (e21286 x y (s z y)))
theorem e21288 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (b z (x*y))) = (a (b y z) y x) :=
  (Eq.symm (e12439 (a (b y z) y x) (a (s z y) y x) (a x y (b z (x*y))) (Eq.symm (e18909 z y x)) (e21287 x y z)))
theorem e21289 [Identities X] [FlexibleAll X] (x y z : X) : (a (b x (s (x*y) z)) x y) = (a y x (z*(K y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a y x j)) (e13822 x y z))) (e21288 y x (s (x*y) z))))
theorem e21290 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a (b x (s (x*y) z)) x y) = (a y x z) :=
  (Eq.symm (e12439 (a y x z) (a y x (z*(K y x))) (a (b x (s (x*y) z)) x y) (Eq.symm (e21271 y x z)) (e21289 x y z)))
theorem e21291 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a (b x (b y (x*z))) x z) = (a z x y) :=
  (e21264 x z y (a z x y) (e21290 x z y))
theorem e21292 [Identities X] [FlexibleAll X] [Twice X] (x y z : X) : (a x y z) = (z*(R (b z (1:X)) y x)) :=
  (Eq.symm (e21253 y z x (a x y z) (e21291 y z x)))
theorem e21293 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (L (x*(R (b x (1:X)) y z)) u w) = (a z y (L x u w)) :=
  (e12439 (L (x*(R (b x (1:X)) y z)) u w) ((L x u w)*(R (b (L x u w) (1:X)) y z)) (a z y (L x u w)) (Eq.symm (e288 x u w y z)) (e21292 z y (L x u w)))
theorem e21294 [Identities X] [FlexibleAll X] [Twice X] (x y z u w : X) : (a x y (L z u w)) = (L (a x y z) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (Eq.symm (e21292 x y z)))) (e21293 z y x u w)))
theorem e21295 [Identities X] [FlexibleAll X] (x y z u w : X) : (((L x y z)*u)*x) = w → ((L x y z)*(u*x)) = w :=
  fun h1 => (e13194 (L x y z) u x w (Eq.trans (congrArg (fun j : X => (((L x y z)*u)*j)) (e13094 x u y z)) h1))
theorem e21296 [Identities X] [FlexibleAll X] (x y z : X) : (T ((L x x y)*z) x) = (z*(L x x y)) :=
  (Eq.symm (e12581 (L x x y) z (T ((L x x y)*z) x) (e18050 ((L x x y)*z) x y)))
theorem e21297 [Identities X] [FlexibleAll X] (x y z : X) : (((L x x y)*z)*x) = (x*(z*(L x x y))) :=
  (Eq.symm (e21070 (z*(L x x y)) (T ((L x x y)*z) x) x (((L x x y)*z)*x) (Eq.symm (e21296 x y z)) (Eq.symm (e13 ((L x x y)*z) x))))
theorem e21298 [Identities X] [FlexibleAll X] (x y z : X) : ((L x x y)*(z*x)) = (x*(z*(L x x y))) :=
  (e21295 x x y z (x*(z*(L x x y))) (e21297 x y z))
theorem e21299 [Identities X] [FlexibleAll X] (x y z : X) : (x*((s y x)*(L x x z))) = ((L x x z)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x x z)*j)) (e17 y x))) (e21298 x z (s y x))))
theorem e21300 (x y z u w : X) : (b x y) = (z*(b u (u*(b z w)))) → (x*w) = y :=
  fun h1 => (e12776 x y z w (Eq.trans h1 (Eq.symm (congrArg (fun j : X => (z*j)) (Eq.symm (e9 u (b z w)))))))
theorem e21301 [Identities X] [FlexibleAll X] (x y z : X) : (a x (b x (1:X)) y) = z → (a (b y (1:X)) x (b x (1:X))) = z :=
  fun h1 => (e17050 x (b y (1:X)) z (Eq.trans (congrArg (fun j : X => (a x (b x (1:X)) j)) (e12437 y)) h1))
theorem e21302 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) y (b y (1:X))) = (a x y y) :=
  (e21301 y x (a x y y) (e17582 y x))
theorem e21303 [Identities X] [FlexibleAll X] (x y : X) : (a (b x (1:X)) y y) = (a x y (b y (1:X))) :=
  (Eq.symm (e17050 y x (a (b x (1:X)) y y) (e17582 y (b x (1:X)))))
theorem e21304 [Identities X] [FlexibleAll X] (x y z : X) : (R x (a y x (b x (1:X))) z) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x j z)) (e21303 y x))) (e17811 x (b y (1:X)) z))

end AimBound.Cert
