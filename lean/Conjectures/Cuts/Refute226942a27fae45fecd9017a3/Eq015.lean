import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq014

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@1:11029. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e8626 [Identities X] (x y z u : X) : (K x (y*(s (K z x) u))) = (K x (y*(b u (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8587 x y z u))) (e8625 x y u z))
theorem e8627 [Identities X] (x y z u : X) : (K x (y*(b ((K x z)*u) (1:X)))) = (K x (y*(b u (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8557 x y z u))) (e8626 x y z u))
theorem e8628 (x y z : X) : (R (R x y z) (y*z) (b (y*z) (1:X))) = (((x*y)*z)*(b (y*z) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b (y*z) (1:X)))) (e72 x y z))) (e314 (R x y z) (y*z))))
theorem e8629 [Identities X] (x y z u w : X) : (K x (R y ((K z x)*u) w)) = (K x (R y u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e5239 x y z u w)) (e5251 x y z u w)))
theorem e8630 [Identities X] (x y z u w : X) : (K x (R y ((K x z)*u) w)) = (K x (R y u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (R y j w))) (e2615 z x u))) (e8629 x y z ((K x z)*u) w)))
theorem e8631 [Identities X] (x y z u : X) : (K x (R (R y (K x z) u) u (b ((K x z)*u) (1:X)))) = (K x (((y*(K x z))*u)*(b ((K x z)*u) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8628 y (K x z) u))) (e8630 x (R y (K x z) u) z u (b ((K x z)*u) (1:X)))))
theorem e8632 [Identities X] (x y z u : X) : (K x (R (R y (K x z) u) u (b ((K x z)*u) (1:X)))) = (K x (((y*(K x z))*u)*(b u (1:X)))) :=
  (Eq.trans (e8631 x y z u) (e8627 x ((y*(K x z))*u) z u))
theorem e8633 [Identities X] (x y z u : X) : (K x (R (R y (K x z) u) u (b ((K x z)*u) (1:X)))) = (K x (R (y*(K x z)) u (b u (1:X)))) :=
  (Eq.trans (e8632 x y z u) (congrArg (fun j : X => (K x j)) (e314 (y*(K x z)) u)))
theorem e8634 [Identities X] (x y z u : X) : (K x (R (R y (K x z) u) u (b ((K x z)*u) (1:X)))) = (K x (R y u (b u (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8633 x y z u))) (e5240 x y z u (b u (1:X))))
theorem e8635 [Identities X] (x y z u : X) : (K x (s y ((K x z)*u))) = (K x (s y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s y j))) (e2556 x z u))) (e4021 x y ((K x z)*u) (T z u))))
theorem e8636 [Identities X] (x y z u : X) : (K x (s ((y*(K x z))*u) u)) = (K x (R y (K x z) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e48 y (K x z) u)))) (e8635 x ((y*(K x z))*u) z u)))
theorem e8637 [Identities X] (x y z u : X) : (K x (R y (K x z) u)) = (K x (y*(K x z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e15 (y*(K x z)) u))) (e8636 x y z u)))
theorem e8638 [Identities X] (x y z u : X) : (K x (R y (K x z) u)) = (K x y) :=
  (Eq.trans (Eq.symm (Eq.symm (e8637 x y z u))) (e6026 x y z))
theorem e8639 [Identities X] (x y z u w v5 : X) : (K x (R (R y (K x z) u) w v5)) = (K x (R y w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e547 y w v5 (K x z) u))) (e8638 x (R y w v5) z u))
theorem e8640 [Identities X] (x y z u : X) : (K x (R y z (b ((K x u)*z) (1:X)))) = (K x (R y z (b z (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8634 x y u z)) (e8639 x y u z z (b ((K x u)*z) (1:X)))))
theorem e8641 [Identities X] (x y z u : X) : (K x (R y z (b ((K x u)*z) (1:X)))) = (K x (L y z (b z (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8640 x y z u))) (e5076 x y z))
theorem e8642 [Identities X] (x y z u : X) : (R (K x y) z (b ((K x u)*z) (1:X))) = (K x (L y z (b z (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6811 x y z (b ((K x u)*z) (1:X))))) (e8641 x y z u))
theorem e8643 [Identities X] (x y z : X) : (R (K x y) z (b ((K y x)*z) (1:X))) = (z*(b ((K y x)*z) (1:X))) :=
  (Eq.trans (Eq.symm (e7073 z (b ((K y x)*z) (1:X)) y x)) (e312 (z*(b ((K y x)*z) (1:X))) ((K y x)*z)))
theorem e8644 [Identities X] (x y z u : X) : (s x ((R (K y z) u (b ((K y z)*u) (1:X)))*x)) = (u*(b ((K y z)*u) (1:X))) :=
  (Eq.trans (e7072 x y z u (b ((K y z)*u) (1:X))) (e8643 z y u))
theorem e8645 [Identities X] (x y z u : X) : (s x ((K y (L z u (b u (1:X))))*x)) = (u*(b ((K y z)*u) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (j*x))) (e8642 y z u z))) (e8644 x y z u))
theorem e8646 [Identities X] (x y z : X) : (x*(b ((K y z)*x) (1:X))) = (K (L z x (b x (1:X))) y) :=
  (Eq.trans (Eq.symm (e8645 (1:X) y z x)) (e2831 (1:X) y (L z x (b x (1:X)))))
theorem e8647 [Identities X] (x y z : X) : (x*(b ((K y z)*x) (1:X))) = (K z (L y x (b x (1:X)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8646 x y z))) (e7216 z x (b x (1:X)) y))
theorem e8648 [Identities X] (x y z : X) : (b x (K y (L z x (b x (1:X))))) = (b ((K z y)*x) (1:X)) :=
  (e117 x (b ((K z y)*x) (1:X)) (K y (L z x (b x (1:X)))) (e8647 x z y))
theorem e8649 [Identities X] (x y z u : X) : ((b x (K y z))*(T (b (b x (K y z)) u) y)) = (b x (T (x*u) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3549 y z (x*u)))) (e527 x (K y z) u y)))
theorem e8650 [Identities X] (x y z u : X) : (K x (b (b y (K x z)) u)) = (b (b y (T (y*u) x)) u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (e8649 y x z u))) (e2725 (b y (K x z)) u x)))
theorem e8651 [Identities X] (x y z : X) : (b (b x (T (x*y) z)) y) = (K z (b (b x (1:X)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e248 x y z))) (e2725 (b x (1:X)) y z))
theorem e8652 [Identities X] (x y z u : X) : (K x (b (b y (K x z)) u)) = (K x (b (b y (1:X)) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8650 x y z u))) (e8651 y u x))
theorem e8653 [Identities X] (x y z : X) : (K x (b (b (b y (1:X)) (1:X)) z)) = (K x (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e1954 y z))) (e3219 x y (b y z)))
theorem e8654 [Identities X] (x y z u : X) : (K x (b (b (b y (1:X)) (K x z)) u)) = (K x (b y u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8652 x (b y (1:X)) z u))) (e8653 x y u))
theorem e8655 [Identities X] (x y z u : X) : (K x (b (b ((K y x)*(b z (1:X))) (1:X)) u)) = (K x (b z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j u))) (e8648 (b z (1:X)) x y))) (e8654 x z (L y (b z (1:X)) (b (b z (1:X)) (1:X))) u))
theorem e8656 [Identities X] (x y z u : X) : (K x (b (b ((b y (1:X))*(K z x)) (1:X)) u)) = (K x (b y u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (b j (1:X)) u))) (e2933 z (b y (1:X)) x))) (e8655 x (T z (b y (1:X))) y u))
theorem e8657 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(b (x*y) z)) = (b ((b (b x (1:X)) (1:X))*y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (e943 x y))) (e3524 x (x*y) z)))
theorem e8658 [Identities X] (x y z u : X) : (K x (b ((K (b y (1:X)) y)*z) u)) = (K x (b z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (j*z) u))) (e374 y))) (e3525 x (b y (1:X)) z u))
theorem e8659 [Identities X] (x y z u w : X) : (K x (b (b ((b (b y (1:X)) (1:X))*z) u) w)) = (K x (b (b (y*z) u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j w))) (e8657 y z u))) (e8658 x y (b (y*z) u) w))
theorem e8660 [Identities X] (x y z u : X) : (K x (b (b (y*(K z x)) (1:X)) u)) = (K x (b (b y (1:X)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8656 x (b y (1:X)) z u)) (e8659 x y (K z x) (1:X) u)))
theorem e8661 [Identities X] (x y z u : X) : (K x (b (b (s (T y x) z) (1:X)) u)) = (K x (b (b (s y z) (1:X)) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (b j (1:X)) u))) (e2035 y z x))) (e8660 x (s y z) (b x (s x (b (s y z) (s (1:X) z)))) u))
theorem e8662 [Identities X] (x y z u : X) : (K x (b y (b z (T u x)))) = (K x (b y (b z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e6384 x z u))) (e2895 x y (s (b z u) (b z (1:X))) (b z (T u x)))))
theorem e8663 [Identities X] (x y z u : X) : (K x (b y (b (s (T z x) u) z))) = (K x (b y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e97 (T z x) u))) (e8662 x y (s (T z x) u) z)))
theorem e8664 [Identities X] (x y z : X) : (K x (b (b (s (T y x) z) (1:X)) (b (s (T y x) z) y))) = (b z (b (s (T y x) z) y)) :=
  (Eq.symm (e3319 (T y x) z (K x (b (b (s (T y x) z) (1:X)) (b (s (T y x) z) y))) (b (s (T y x) z) y) (e7112 (s (T y x) z) y x)))
theorem e8665 [Identities X] (x y z : X) : (K x (b (b (s (T y x) z) (1:X)) z)) = (b z (b (s (T y x) z) y)) :=
  (Eq.trans (Eq.symm (e8663 x (b (s (T y x) z) (1:X)) y z)) (e8664 x y z))
theorem e8666 [Identities X] (x y z : X) : (K x (b (b (s y z) (1:X)) z)) = (b z (b (s (T y x) z) y)) :=
  (Eq.trans (Eq.symm (e8661 x y z z)) (e8665 x y z))
theorem e8667 [Identities X] (x y z : X) : (b (s (T x y) z) x) = (z*(K y (b (b (s x z) (1:X)) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (z*j)) (Eq.symm (e8666 y x z)))) (e3 z (b (s (T x y) z) x))))
theorem e8668 [Identities X] (x y z u : X) : (K (b ((s (1:X) x)*y) z) u) = (K (b ((b x (1:X))*y) z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j u)) (e7160 x y z))) (e3713 x (b ((b x (1:X))*y) z) u))
theorem e8669 [Identities X] (x y z : X) : (K (b ((b x (1:X))*(b y (1:X))) (1:X)) z) = ((s (1:X) x)*(b y (T (y*x) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e6607 x y z)) (e8668 x (b y (1:X)) (1:X) z)))
theorem e8670 [Identities X] (x y z : X) : (K (b ((b (b x y) (1:X))*(b x (1:X))) (1:X)) z) = ((s (1:X) (b x y))*(b x (T y z))) :=
  (Eq.trans (e8669 (b x y) x z) (congrArg (fun j : X => ((s (1:X) (b x y))*(b x (T j z)))) (e3 x y)))
theorem e8671 [Identities X] (x y z : X) : ((s (1:X) (b x y))*(b x (T y z))) = (K y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e7244 x y z)) (e8670 x y z)))
theorem e8672 [Identities X] (x y z : X) : ((s (1:X) x)*(b y (T (y*x) z))) = (K (y*x) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) j)*(b y (T (y*x) z)))) (e9 y x))) (e8671 y (y*x) z))
theorem e8673 [Identities X] (x y z : X) : (s (1:X) ((s (1:X) x)*(b y (T (y*x) z)))) = (K z (b ((b x (1:X))*(b y (1:X))) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e8669 x y z))) (e2533 (b ((b x (1:X))*(b y (1:X))) (1:X)) z))
theorem e8674 [Identities X] (x y z : X) : (K x (b ((b y (1:X))*(b z (1:X))) (1:X))) = (s (1:X) (K (z*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e8672 y z x))) (e8673 y z x)))
theorem e8675 [Identities X] (x y z : X) : (K x (b ((b y (1:X))*(b z (1:X))) (1:X))) = (K x (z*y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8674 x y z))) (e2533 (z*y) x))
theorem e8676 [Identities X] (x y z : X) : (b (s (1:X) x) (K y (b ((b x (1:X))*z) (1:X)))) = (x*(K y (b z x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (e7172 y z x))) (e7616 x (K y (b z x))))
theorem e8677 [Identities X] (x y z : X) : (b (s (1:X) x) (K y (z*x))) = (x*(K y (b (b z (1:X)) x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (e8675 y x z))) (e8676 x y (b z (1:X))))
theorem e8678 [Identities X] (x y z : X) : (x*(K y (b (b (s z x) (1:X)) x))) = (b (s (1:X) x) (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) (K y j))) (e17 z x))) (e8677 x y (s z x))))
theorem e8679 [Identities X] (x y z : X) : (b (s (T x y) z) x) = (b (s (1:X) z) (K y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8667 x y z))) (e8678 z y x))
theorem e8680 [Identities X] (x y z : X) : (b (s (1:X) (b x (T y z))) (K z y)) = (b x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e165 (T y z) x))) (e8679 y z (b x (T y z)))))
theorem e8681 [Identities X] (x y z u w : X) : ((L (L x y z) u w)*x) = (x*(L (L x y z) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(L j u w))) (e3575 x y z))) (e77 x (L x y z) u w)))
theorem e8682 [Identities X] (x y z u w : X) : (T x (L (L x y z) u w)) = x :=
  (e25 (L (L x y z) u w) x x (e8681 x y z u w))
theorem e8683 [Identities X] (x y z u w v5 : X) : (K x (s (L (L x y z) u w) v5)) = (K x (b v5 (L (L x y z) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (s (L (L x y z) u w) v5))) (e8682 x y z u w))) (e4755 x (L (L x y z) u w) v5))
theorem e8684 [Identities X] (x y z u w v5 v6 : X) : (K x (b (s (1:X) (b y (T (L (L x z u) w v5) v6))) (K v6 (L (L x z u) w v5)))) = (K x (s (L (L x z u) w v5) y)) :=
  (Eq.symm (Eq.trans (e8683 x z u w v5 y) (congrArg (fun j : X => (K x j)) (Eq.symm (e8680 y (L (L x z u) w v5) v6)))))
theorem e8685 [Identities X] (x y z u w v5 v6 : X) : (K x (b (s (1:X) (b y (T (L (L x z u) w v5) v6))) (K v6 (L (L x z u) w v5)))) = (K x (b y (L (L x z u) w v5))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8684 x y z u w v5 v6))) (e8683 x z u w v5 y))
theorem e8686 [Identities X] (x y z u w v5 v6 : X) : (K x (b (s (1:X) (b y (L (T (L x z u) w) v5 v6))) (K w (L (L x z u) v5 v6)))) = (K x (b y (L (L x z u) v5 v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (s (1:X) (b y j)) (K w (L (L x z u) v5 v6))))) (Eq.symm (e41 (L x z u) w v5 v6)))) (e8685 x y z u v5 v6 w))
theorem e8687 [Identities X] (x y z u w v5 v6 : X) : (K x (b (s (1:X) (b y (L (L (T x z) u w) v5 v6))) (K z (L (L x u w) v5 v6)))) = (K x (b y (L (L x u w) v5 v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (s (1:X) (b y (L j v5 v6))) (K z (L (L x u w) v5 v6))))) (Eq.symm (e41 x z u w)))) (e8686 x y u w z v5 v6))
theorem e8688 [Identities X] (x y z : X) : (K x (s (b y z) z)) = (K x (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e165 z y))) (e2834 x z (b y z))))
theorem e8689 [Identities X] (x y z : X) : (K x (b y (K z x))) = (K x (b y (1:X))) :=
  (Eq.trans (Eq.symm (e2744 x (b y (K z x)) z)) (e8688 x y (K z x)))
theorem e8690 [Identities X] (x y z u w : X) : (K x (b y (K z (L x u w)))) = (K x (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e3750 z u x w))) (e8689 x y (L z ((b z u)*x) w)))
theorem e8691 [Identities X] (x y z u w v5 v6 : X) : (K x (b y (K z (L (L x u w) v5 v6)))) = (K x (b y (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b y j))) (e3750 z v5 (L x u w) v6))) (e8690 x y (L z ((b z v5)*(L x u w)) v6) u w))
theorem e8692 [Identities X] (x y z u w v5 v6 : X) : (K x (b (s (1:X) (b y (L (L (T x z) u w) v5 v6))) (1:X))) = (K x (b y (L (L x u w) v5 v6))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8687 x y z u w v5 v6)) (e8691 x (s (1:X) (b y (L (L (T x z) u w) v5 v6))) z u w v5 v6)))
theorem e8693 [Identities X] (x y z u w v5 v6 : X) : (K x (b y (L (L (T x z) u w) v5 v6))) = (K x (b y (L (L x u w) v5 v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e97 (1:X) (b y (L (L (T x z) u w) v5 v6))))) (e8692 x y z u w v5 v6))
theorem e8694 [Identities X] (x y z : X) : (T (T (s (x*y) x) z) (y*x)) = (T (L y x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j z)) (e176 x y))) (e63 (s (x*y) x) (y*x) z)))
theorem e8695 [Identities X] (x y z : X) : (T (T (s (x*y) x) z) (y*x)) = (L (T y z) x y) :=
  (Eq.symm (Eq.trans (e41 y z x y) (Eq.symm (e8694 x y z))))
theorem e8696 [Identities X] (x y : X) : (T (b (b x y) (T y x)) (x*y)) = (L (T x (b x y)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (x*y))) (e1030 y x))) (e8695 y x (b x y)))
theorem e8697 [Identities X] (x y z u : X) : (K x (b ((T y z)*(b y u)) (1:X))) = (K x (b ((T y z)*u) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e875 y z u))) (e2484 x y ((T y z)*u)))
theorem e8698 [Identities X] (x y z u : X) : (K x (b ((K y z)*u) (1:X))) = (K x (b u (K z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (e2524 z y u))) (e2484 x (K z y) u))
theorem e8699 [Identities X] (x y z u : X) : (K x (b ((T y z)*(b y u)) (1:X))) = (K x (b u (K z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j (1:X)))) (Eq.symm (e2768 y z u)))) (e8698 x y z u))
theorem e8700 [Identities X] (x y z u : X) : (K x (b ((T y z)*u) y)) = (K x (b u (K z y))) :=
  (Eq.trans (Eq.symm (e8697 x y z u)) (e8699 x y z u))
theorem e8701 [Identities X] (x y z u : X) : (K x (b (b (T y z) u) (K z y))) = (K x (b u y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j y))) (e3 (T y z) u))) (e8700 x y z (b (T y z) u))))
theorem e8702 [Identities X] (x y z u w : X) : (K x (b (b (T (L x y z) u) w) (1:X))) = (K x (b w (L x y z))) :=
  (Eq.trans (Eq.symm (e8690 x (b (T (L x y z) u) w) u y z)) (e8701 x (L x y z) u w))
theorem e8703 [Identities X] (x y z u w : X) : (K x (b (b (L (T x y) z u) w) (1:X))) = (K x (b w (L x z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (b j w) (1:X)))) (Eq.symm (e41 x y z u)))) (e8702 x z u y w))
theorem e8704 [Identities X] (x y z u w : X) : (K x (b y (L (T x z) u w))) = (K x (b y (L x u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8703 x z u w y)) (e2484 x (L (T x z) u w) y)))
theorem e8705 [Identities X] (x y z u w : X) : (K (b (b x y) (T y x)) (b z (L (L (T x (b x y)) y x) u w))) = (K (b (b x y) (T y x)) (b z (L (b (b x y) (T y x)) u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (b x y) (T y x)) (b z (L j u w)))) (e8696 x y))) (e8704 (b (b x y) (T y x)) z (x*y) u w))
theorem e8706 [Identities X] (x y z : X) : (K (b (b x y) (T y x)) z) = (K x z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e6039 x y))) (e2513 x (b x y) z))
theorem e8707 [Identities X] (x y z u w : X) : (K (b (b x y) (T y x)) (b z (L (b (b x y) (T y x)) u w))) = (K x (b z (L (L (T x (b x y)) y x) u w))) :=
  (Eq.trans (Eq.symm (e8705 x y z u w)) (e8706 x y (b z (L (L (T x (b x y)) y x) u w))))
theorem e8708 [Identities X] (x y z u w : X) : (K (b (b x y) (T y x)) (b z (L (b (b x y) (T y x)) u w))) = (K x (b z (L (L x y x) u w))) :=
  (Eq.trans (e8707 x y z u w) (e8693 x z (b x y) y x u w))
theorem e8709 [Identities X] (x y z u w : X) : (K (b (b x y) (T y x)) (b z (L (b (b x y) (T y x)) u w))) = (K (b (b x y) (T y x)) (b z (L (T x (b x y)) u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (b x y) (T y x)) (b z (L j u w)))) (e1031 x y))) (e8704 (b (b x y) (T y x)) z y u w)))
theorem e8710 [Identities X] (x y z u w : X) : (K (b (b x y) (T y x)) (b z (L (b (b x y) (T y x)) u w))) = (K x (b z (L (T x (b x y)) u w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8709 x y z u w))) (e8706 x y (b z (L (T x (b x y)) u w))))
theorem e8711 [Identities X] (x y z u w : X) : (K (b (b x y) (T y x)) (b z (L (b (b x y) (T y x)) u w))) = (K x (b z (L x u w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8710 x y z u w))) (e8704 x z (b x y) u w))
theorem e8712 [Identities X] (x y z u w : X) : (K x (b y (L (L x z x) u w))) = (K x (b y (L x u w))) :=
  (Eq.trans (Eq.symm (e8708 x z y u w)) (e8711 x z y u w))
theorem e8713 [Identities X] (x y z u w v5 : X) : ((L ((L x y z)*(K u (L x y z))) w v5)*u) = (u*(L (L x w v5) y z)) :=
  (Eq.trans (e2790 (L x y z) u w v5) (congrArg (fun j : X => (u*j)) (e190 x y z w v5)))
theorem e8714 [Identities X] (x y z u w v5 : X) : ((L (L (x*(K y x)) z u) w v5)*y) = (y*(L (L x w v5) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j w v5)*y)) (e2791 x z u y))) (e8713 x z u y w v5))
theorem e8715 [Identities X] (x y z : X) : (b (s (x*(s y z)) z) (s (x*y) z)) = (L z (s y z) x) :=
  (Eq.symm (Eq.trans (e8406 z (s y z) x) (congrArg (fun j : X => (b (s (x*(s y z)) z) (s (x*j) z))) (e17 y z))))
theorem e8716 [Identities X] (x y : X) : (b (s ((T x y)*y) x) (s (x*(x*y)) x)) = (L x (s (x*y) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s j x) (s (x*(x*y)) x))) (Eq.symm (e1650 x y)))) (e8715 x (x*y) x))
theorem e8717 [Identities X] (x y : X) : ((T x y)*(y*x)) = (x*(x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1718 y x))) (e1742 x y (y*x))))
theorem e8718 [Identities X] (x y : X) : (b (s ((T x y)*y) x) (s (x*(x*y)) x)) = (L x y (T x y)) :=
  (Eq.symm (Eq.trans (e8406 x y (T x y)) (congrArg (fun j : X => (b (s ((T x y)*y) x) (s j x))) (e8717 x y))))
theorem e8719 [Identities X] (x y : X) : (L x (s (x*y) x) x) = (L x y (T x y)) :=
  (Eq.trans (Eq.symm (e8716 x y)) (e8718 x y))
theorem e8720 [Identities X] (x y : X) : ((L x (T y x) x)*(T y x)) = ((T y x)*(T x (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T y x)*(T x j))) (e23 x y))) (e175 (T y x) x)))
theorem e8721 [Identities X] (x y z : X) : ((T x y)*z) = ((L y (T x y) y)*(T x y)) → (T y (x*y)) = z :=
  fun h1 => (e24 (T x y) (T y (x*y)) z (Eq.trans (Eq.symm (e8720 y x)) (Eq.symm h1)))
theorem e8722 [Identities X] (x y : X) : (L (T x y) (T y x) x) = (T x (y*x)) :=
  (Eq.symm (e8721 y x (L (T x y) (T y x) x) (e5351 y x (T y x) x)))
theorem e8723 [Identities X] (x y : X) : ((L x (T y x) x)*y) = (y*(T x (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (y*j)) (e8722 x y))) (e77 y x (T y x) x)))
theorem e8724 [Identities X] (x y : X) : (L x (T y x) x) = (L x y x) :=
  (e16 (L x y x) y (y*(T x (y*x))) (L x (T y x) x) (Eq.symm (e2304 y x)) (e8723 x y))
theorem e8725 [Identities X] (x y : X) : (L x (s (x*y) x) x) = (L x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j x)) (e53 x y))) (e8724 x (s (x*y) x))))
theorem e8726 [Identities X] (x y : X) : (L x y (T x y)) = (L x y x) :=
  (Eq.trans (Eq.symm (e8719 x y)) (e8725 x y))
theorem e8727 [Identities X] (x y : X) : (L (x*(K y x)) y (x*(K y x))) = (L (x*(K y x)) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (x*(K y x)) y j)) (e2592 x y))) (e8726 (x*(K y x)) y)))
theorem e8728 [Identities X] (x y : X) : (T (L x y x) y) = (T x (y*x)) :=
  (e25 y (T x (y*x)) (L x y x) (e2304 y x))
theorem e8729 [Identities X] (x y z u : X) : (x*(L (T y (x*y)) z u)) = ((L (L y x y) z u)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(L j z u))) (e8728 y x))) (e77 x (L y x y) z u))
theorem e8730 [Identities X] (x y : X) : (T x y) = (b (s y x) (s (x*y) x)) :=
  (Eq.symm (e117 (s y x) (T x y) (s (x*y) x) (e731 y x)))
theorem e8731 [Identities X] (x y z u w : X) : ((s x y)*(L (b (s x y) (s z y)) u w)) = (s (x*(L (b x z) u w)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(L (b x j) u w)) y)) (e17 z y))) (e184 x (s z y) y u w)))
theorem e8732 [Identities X] (x y z u : X) : (s (x*(L (b x (y*x)) z u)) y) = ((s x y)*(L (T y x) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s x y)*(L j z u))) (Eq.symm (e8730 y x)))) (e8731 x y (y*x) z u)))
theorem e8733 [Identities X] (x y z u : X) : ((s x y)*(L (T y x) z u)) = (s ((L y z u)*x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e2059 x y z u))) (e8732 x y z u)))
theorem e8734 [Identities X] (x y z u : X) : (s ((L x y z)*(u*x)) x) = (u*(L (T x (u*x)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (T x (u*x)) y z))) (e15 u x))) (e8733 (u*x) x y z)))
theorem e8735 [Identities X] (x y z u : X) : (T (x*(L (T y (x*y)) z u)) y) = (b y ((L y z u)*(x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e8734 y z u x))) (e43 ((L y z u)*(x*y)) y))
theorem e8736 [Identities X] (x y z u : X) : (T (x*(L (T y (x*y)) z u)) y) = ((L y z u)*(b y (x*y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8735 x y z u))) (e7468 y z u (x*y)))
theorem e8737 [Identities X] (x y z u : X) : (T (x*(L (T y (x*y)) z u)) y) = ((L y z u)*(T x y)) :=
  (Eq.trans (e8736 x y z u) (congrArg (fun j : X => ((L y z u)*j)) (Eq.symm (e13 x y))))
theorem e8738 [Identities X] (x y z u : X) : (T ((L (L x y x) z u)*y) x) = ((L x z u)*(T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e8729 y x z u))) (e8737 y x z u))
theorem e8739 [Identities X] (x y z u : X) : (T ((L (L (x*(K y x)) y (x*(K y x))) z u)*y) (x*(K y x))) = ((L (x*(K y x)) z u)*(T y x)) :=
  (Eq.trans (e8738 (x*(K y x)) y z u) (congrArg (fun j : X => ((L (x*(K y x)) z u)*j)) (e4899 y x)))
theorem e8740 [Identities X] (x y z u : X) : (T ((L (L (x*(K y x)) y x) z u)*y) (x*(K y x))) = ((L (x*(K y x)) z u)*(T y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((L j z u)*y) (x*(K y x)))) (e8727 x y))) (e8739 x y z u))
theorem e8741 [Identities X] (x y z u : X) : (T (x*(L (L y z u) x y)) (y*(K x y))) = ((L (y*(K x y)) z u)*(T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (y*(K x y)))) (e8714 y x x y z u))) (e8740 y x z u))
theorem e8742 [Identities X] (x y : X) : (s ((T x y)*y) (T x y)) = (y*(K x y)) :=
  (Eq.trans (e2350 (T x y) y) (congrArg (fun j : X => (y*j)) (e3901 x y)))
theorem e8743 [Identities X] (x y z u : X) : ((L (x*(K y x)) z u)*(T y x)) = ((T y x)*(L x z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j z u)*(T y x))) (e8742 y x))) (e78 (T y x) x z u))
theorem e8744 [Identities X] (x y z u : X) : (T (x*(L (L y z u) x y)) (y*(K x y))) = ((T x y)*(L y z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8741 x y z u))) (e8743 y x z u))
theorem e8745 [Identities X] (x y z u : X) : (T (x*(L (L y x y) z u)) (y*(K x y))) = ((T x y)*(L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*j) (y*(K x y)))) (e190 y z u x y))) (e8744 x y z u))
theorem e8746 [Identities X] (x y z : X) : (T x (y*(K z y))) = (T x (T y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (T j z))) (e2592 y z))) (e4928 x (y*(K z y)) z)))
theorem e8747 [Identities X] (x y z u : X) : (T (x*(L (L y x y) z u)) (T y x)) = ((T x y)*(L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8745 x y z u)) (e8746 (x*(L (L y x y) z u)) y x)))
theorem e8748 [Identities X] (x y z : X) : (T (x*y) (T z (b y (1:X)))) = (T (x*y) (T z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*y) j)) (e2627 z x y))) (e3776 (x*y) z x))
theorem e8749 [Identities X] (x y z : X) : (T (x*y) (T z y)) = (T (x*y) (T z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8748 x y z)) (e3360 (x*y) z y)))
theorem e8750 [Identities X] (x y z u w v5 : X) : (T (x*(L (L y z u) w v5)) (T y x)) = (T (x*(L (L y z u) w v5)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(L (L y z u) w v5)) j)) (e8682 y z u w v5))) (e8749 x (L (L y z u) w v5) y)))
theorem e8751 [Identities X] (x y z u : X) : (T (x*(L (L y x y) z u)) y) = ((T x y)*(L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8747 x y z u)) (e8750 x y x y z u)))
theorem e8752 [Identities X] (x y z : X) : ((K x (s y (b z (1:X))))*(b z (T (z*y) x))) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s y (b z (1:X))))*j)) (e248 z y x))) (e3938 x y (b z (1:X))))
theorem e8753 [Identities X] (x y z u : X) : ((K x (s (L (L x y x) z u) (b y (1:X))))*(b y ((T y x)*(L x z u)))) = (L (L x y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (s (L (L x y x) z u) (b y (1:X))))*(b y j))) (e8751 y x z u))) (e8752 x (L (L x y x) z u) y))
theorem e8754 [Identities X] (x y z u : X) : ((K x (b (b y (1:X)) (L (L x y x) z u)))*(b y ((T y x)*(L x z u)))) = (L (L x y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y ((T y x)*(L x z u))))) (e8683 x y x z u (b y (1:X))))) (e8753 x y z u))
theorem e8755 [Identities X] (x y z u : X) : ((K x (b (b y (1:X)) (L x z u)))*(b y ((T y x)*(L x z u)))) = (L (L x y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y ((T y x)*(L x z u))))) (e8712 x (b y (1:X)) y z u))) (e8754 x y z u))
theorem e8756 [Identities X] (x y z u : X) : ((K x (b (1:X) (y*(L x z u))))*(b y ((T y x)*(L x z u)))) = (L (L x y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y ((T y x)*(L x z u))))) (e8468 x y (1:X) z u))) (e8755 x y z u))
theorem e8757 [Identities X] (x y z u : X) : ((K x (y*(L x z u)))*(b y ((T y x)*(L x z u)))) = (L (L x y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x j)*(b y ((T y x)*(L x z u))))) (e10 (y*(L x z u))))) (e8756 x y z u))
theorem e8758 [Identities X] (x y z u : X) : ((K x (y*(L x z u)))*((K y x)*(L x z u))) = (L (L x y x) z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (y*(L x z u)))*j)) (e2704 y x (L x z u)))) (e8757 x y z u))
theorem e8759 [Identities X] (x y z u : X) : (T (x*(K y z)) (K y u)) = ((T x (K y u))*(K y z)) :=
  (Eq.trans (Eq.symm (e6139 y z (x*(K y z)) u)) (e887 (K y z) x (K y u)))
theorem e8760 [Identities X] (x y z : X) : (T x (K y (z*x))) = (T x (K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (K y j))) (e15 z x))) (e7847 x y (z*x))))
theorem e8761 [Identities X] (x y z : X) : ((T x (K y z))*(K y (z*x))) = ((K y (z*x))*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y (z*x)))) (e8760 x y z))) (e3180 x y (z*x)))
theorem e8762 [Identities X] (x y z : X) : (T (x*(K y (z*x))) (K y z)) = ((K y (z*x))*x) :=
  (Eq.trans (Eq.symm (Eq.symm (e8759 x y (z*x) z))) (e8761 x y z))
theorem e8763 [Identities X] (x y : X) : (s (T x y) (T y x)) = (s x (T (T y x) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T y x))) (e1744 x y))) (e2551 x (T y x)))
theorem e8764 [Identities X] (x y z : X) : (s (x*(K y (z*x))) (T (T (K y z) (x*(K y (z*x)))) (x*(K y (z*x))))) = (s ((K y (z*x))*x) (T (K y z) (x*(K y (z*x))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T (K y z) (x*(K y (z*x)))))) (e8762 x y z))) (e8763 (x*(K y (z*x))) (K y z))))
theorem e8765 [Identities X] (x y z : X) : (s (x*(K y (z*x))) (T (T (K y z) (x*(K y (z*x)))) (x*(K y (z*x))))) = (s ((K y (z*x))*x) (K y (T z (x*(K y (z*x)))))) :=
  (Eq.trans (e8764 x y z) (congrArg (fun j : X => (s ((K y (z*x))*x) j)) (Eq.symm (e2558 y z (x*(K y (z*x)))))))
theorem e8766 [Identities X] (x y z : X) : (s (x*(K y (z*x))) (T (T (K y z) (x*(K y (z*x)))) (x*(K y (z*x))))) = (s ((K y (z*x))*x) (K y (T z x))) :=
  (Eq.trans (e8765 x y z) (congrArg (fun j : X => (s ((K y (z*x))*x) j)) (e4976 y z x (z*x))))
theorem e8767 [Identities X] (x y z : X) : (s (x*(K y (z*x))) (T (T (K y z) (x*(K y (z*x)))) (x*(K y (z*x))))) = (((K y (z*x))*x)*(K z (T y x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8766 x y z))) (e6185 ((K y (z*x))*x) y z x))
theorem e8768 [Identities X] (x y z u : X) : (L (K x y) z (K y u)) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2891 y (s z y) u))) (e2489 x y z (K y u))))
theorem e8769 [Identities X] (x y z u w : X) : (L (K x (T y z)) u (K y w)) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x (T y z)) u j)) (e2600 y z w))) (e8768 x (T y z) u (T w z)))
theorem e8770 [Identities X] (x y z u w : X) : (((K x y)*z)*(K u (T x w))) = ((K x y)*(z*(K u (T x w)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((K x y)*z)*j)) (e8769 u x w z y))) (e37 (K x y) z (K u (T x w))))
theorem e8771 [Identities X] (x y z : X) : (s (x*(K y (z*x))) (T (T (K y z) (x*(K y (z*x)))) (x*(K y (z*x))))) = ((K y (z*x))*(x*(K z (T y x)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8767 x y z))) (e8770 y (z*x) x z x))
theorem e8772 [Identities X] (x y z : X) : (s (x*(K y (z*x))) (T (T (K y z) (x*(K y (z*x)))) (x*(K y (z*x))))) = ((K y (z*x))*((K z y)*x)) :=
  (Eq.trans (e8771 x y z) (congrArg (fun j : X => ((K y (z*x))*j)) (e2557 x z y)))
theorem e8773 [Identities X] (x y z : X) : (s (x*(K y (z*x))) (K y z)) = ((K y (z*x))*((K z y)*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(K y (z*x))) j)) (e2593 y z (x*(K y (z*x)))))) (e8772 x y z))
theorem e8774 [Identities X] (x y z : X) : ((x*(K y (z*x)))*(K z y)) = ((K y (z*x))*((K z y)*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8773 x y z)) (e2795 (x*(K y (z*x))) y z)))
theorem e8775 [Identities X] (x y z : X) : ((K x (y*z))*((K y x)*z)) = (z*((K x (y*z))*(K y x))) :=
  (Eq.trans (Eq.symm (e8774 z x y)) (e4609 z x (y*z) y))
theorem e8776 [Identities X] (x y z u : X) : ((L x y z)*((K x (u*(L x y z)))*(K u x))) = (L (L x u x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (e8758 x u y z)) (e8775 x u (L x y z))))
theorem e8777 [Identities X] (x y z u : X) : ((L x y z)*((K u x)*(K x (u*(L x y z))))) = (L (L x u x) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (e2653 x (u*(L x y z)) u))) (e8776 x y z u))
theorem e8778 [Identities X] (x y z u : X) : ((L x y z)*(b (a x u (L x y z)) (1:X))) = (L (L x u x) y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (e8460 u x y z))) (e8777 x y z u))
theorem e8779 [Identities X] (x y z u : X) : (b (L x y z) (L (L x u x) y z)) = (b (a x u (L x y z)) (1:X)) :=
  (e117 (L x y z) (b (a x u (L x y z)) (1:X)) (L (L x u x) y z) (e8778 x y z u))
theorem e8780 [Identities X] (x y z : X) : (b (T x y) ((K x y)*z)) = (b x z) :=
  (e117 (T x y) (b x z) ((K x y)*z) (e2768 x y z))
theorem e8781 [Identities X] (x y z : X) : (b (T x y) (L (T x y) z x)) = (b x (L x z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x y) j)) (e5405 x y z))) (e8780 x y (L x z x)))
theorem e8782 [Identities X] (x y z u : X) : ((b x (L x y z))*(K (b (b (L x y z) (1:X)) (1:X)) u)) = ((b x (1:X))*(T (b (b x (1:X)) (b x (L x y z))) u)) :=
  (Eq.symm (Eq.trans (e2361 (b x (1:X)) (b x (L x y z)) u) (congrArg (fun j : X => ((b x (L x y z))*(K (b j (1:X)) u))) (e5923 x y z))))
theorem e8783 [Identities X] (x y z u : X) : ((b x (L x y z))*(K (b (b (L x y z) (1:X)) (1:X)) u)) = ((b x (1:X))*(T (L (b (b x (1:X)) (b x x)) y z) u)) :=
  (Eq.trans (e8782 x y z u) (congrArg (fun j : X => ((b x (1:X))*(T j u))) (Eq.symm (e7209 x x y z))))
theorem e8784 [Identities X] (x y z u : X) : ((b x (L x y z))*(K (b (b (L x y z) (1:X)) (1:X)) u)) = ((b x (1:X))*(T (L (b (b x (1:X)) (1:X)) y z) u)) :=
  (Eq.trans (e8783 x y z u) (congrArg (fun j : X => ((b x (1:X))*(T (L (b (b x (1:X)) j) y z) u))) (e243 x)))
theorem e8785 [Identities X] (x y z u : X) : ((b x (L x y z))*(K (b (b (L x y z) (1:X)) (1:X)) u)) = ((b x (1:X))*(L (T (b (b x (1:X)) (1:X)) u) y z)) :=
  (Eq.trans (e8784 x y z u) (congrArg (fun j : X => ((b x (1:X))*j)) (Eq.symm (e41 (b (b x (1:X)) (1:X)) u y z))))
theorem e8786 [Identities X] (x y z u w : X) : ((b x y)*(L (T (b (b x y) y) z) u w)) = ((L (T x z) u w)*(b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*(L j u w))) (e5637 x z y))) (e77 (b x y) (T x z) u w))
theorem e8787 [Identities X] (x y z u : X) : ((b x (L x y z))*(K (b (b (L x y z) (1:X)) (1:X)) u)) = ((L (T x u) y z)*(b x (1:X))) :=
  (Eq.trans (Eq.symm (Eq.symm (e8785 x y z u))) (e8786 x (1:X) u y z))
theorem e8788 [Identities X] (x y z u : X) : ((b x (L x y z))*(K (b (b (L x y z) (1:X)) (1:X)) u)) = (b x (L (T x u) y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8787 x y z u))) (e7765 x u y z))
theorem e8789 [Identities X] (x y z u : X) : ((b x (L x y z))*(K (L x y z) u)) = (b x (L (T x u) y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L x y z))*j)) (e1141 (L x y z) u))) (e8788 x y z u))
theorem e8790 [Identities X] (x y z u : X) : (K (b x (L (T x y) z u)) x) = (K (b x (L x z u)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e8789 x z u y))) (e2967 (b x (L x z u)) x z u y))
theorem e8791 [Identities X] (x y z : X) : (T (b x (L x y z)) x) = (b x (L x y z)) :=
  (Eq.trans (e13 (b x (L x y z)) x) (congrArg (fun j : X => (b x j)) (e6688 x y z)))
theorem e8792 [Identities X] (x y z : X) : (K (b x (L x y z)) x) = (1:X) :=
  (e0 (b x (L x y z)) x (e8791 x y z))
theorem e8793 [Identities X] (x y z u : X) : (K (b x (L (T x y) z u)) x) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e8790 x y z u))) (e8792 x z u))
theorem e8794 [Identities X] (x y z u : X) : (b (b (R x y z) (T x u)) (T x u)) = (R x y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (T x u))) (e6732 x u y z))) (e97 (T x u) (R x y z)))
theorem e8795 [Identities X] (x y z u w : X) : (s (T x y) (T (R x z u) w)) = (b (T (R x z u) w) (T x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) (T j w))) (e8794 x z u y))) (e3848 (T x y) (R x z u) w))
theorem e8796 [Identities X] (x y z u w : X) : (s (T x y) (T (R x z u) w)) = (b (R (T x w) z u) (T x y)) :=
  (Eq.trans (e8795 x y z u w) (congrArg (fun j : X => (b j (T x y))) (Eq.symm (e55 x w z u))))
theorem e8797 [Identities X] (x y z : X) : (b (T x y) (x*(T y (T x z)))) = (T (T y (T x z)) (T x y)) :=
  (Eq.symm (Eq.trans (e13 (T y (T x z)) (T x y)) (congrArg (fun j : X => (b (T x y) j)) (e5399 y x z))))
theorem e8798 [Identities X] (x y z : X) : (b (T x y) (x*(T y (T x z)))) = (T (T y x) (T x z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8797 x y z))) (e2252 y (T x z) x))
theorem e8799 [Identities X] (x y z : X) : ((K x y)*(T x (T y z))) = (T (T x y) (T y z)) :=
  (Eq.trans (Eq.symm (e3473 y x (T x (T y z)))) (e8798 y x z))
theorem e8800 [Identities X] (x y z : X) : ((T x (T y z))*(K x y)) = (T (T x y) (T y z)) :=
  (Eq.trans (e2567 x (T y z) y) (e8799 x y z))
theorem e8801 [Identities X] (x y z : X) : ((T x (T y z))*(K x y)) = (T (T x (T y z)) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e8800 x y z))) (e63 x y (T y z)))
theorem e8802 [Identities X] (x y z : X) : (K (T x (T y z)) y) = (K x y) :=
  (Eq.symm (e2 (T x (T y z)) (K (T x (T y z)) y) (T (T x (T y z)) y) (K x y) (Eq.symm (e2349 (T x (T y z)) y)) (e8801 x y z)))
theorem e8803 [Identities X] (x y z : X) : (K (s x (T y z)) y) = (K (b (T y z) x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j y)) (e43 x (T y z)))) (e8802 (s x (T y z)) y z)))
theorem e8804 [Identities X] (x y z : X) : (K (s x (T y z)) y) = (K (b y x) y) :=
  (Eq.trans (e8803 x y z) (e3843 y z x))
theorem e8805 [Identities X] (x y z : X) : ((s x (T y z))*(K (b y x) y)) = (T (s x (T y z)) y) :=
  (Eq.symm (Eq.trans (e2349 (s x (T y z)) y) (congrArg (fun j : X => ((s x (T y z))*j)) (e8804 x y z))))
theorem e8806 [Identities X] (x y z u : X) : ((s (T x y) (T (R x z x) u))*(K (b x (L (T x y) z x)) (R x z x))) = (T (s (T x y) (T (R x z x) u)) (R x z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (T x y) (T (R x z x) u))*(K j (R x z x)))) (e6709 x z y))) (e8805 (T x y) (R x z x) u))
theorem e8807 [Identities X] (x y z u : X) : ((b (R (T x y) z x) (T x u))*(K (b x (L (T x u) z x)) (R x z x))) = (T (s (T x u) (T (R x z x) y)) (R x z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (b x (L (T x u) z x)) (R x z x)))) (e8796 x u z x y))) (e8806 x u z y))
theorem e8808 [Identities X] (x y z u : X) : ((b (R (T x y) z x) (T x u))*(K (b x (L (T x u) z x)) x)) = (T (s (T x u) (T (R x z x) y)) (R x z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (R (T x y) z x) (T x u))*j)) (e3456 (b x (L (T x u) z x)) x z))) (e8807 x y z u))
theorem e8809 [Identities X] (x y z u : X) : (T (s (T x y) (T (R x z x) u)) (R x z x)) = ((b (R (T x u) z x) (T x y))*(1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b (R (T x u) z x) (T x y))*j)) (e8793 x y z x))) (e8808 x u z y)))
theorem e8810 [Identities X] (x y z u : X) : (T (s (T x y) (T (R x z x) u)) (R x z x)) = (b (R (T x u) z x) (T x y)) :=
  (Eq.symm (e111 (b (R (T x u) z x) (T x y)) (T (s (T x y) (T (R x z x) u)) (R x z x)) (Eq.symm (e8809 x y z u))))
theorem e8811 [Identities X] (x y z : X) : (s (x*(y*(K z x))) x) = (s (x*y) (T x z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (e2770 x y z))) (e5191 (x*y) z x))
theorem e8812 [Identities X] (x y z : X) : (T (s (x*y) (T x z)) x) = (y*(K z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j x)) (e8811 x y z))) (e53 x (y*(K z x))))
theorem e8813 [Identities X] (x y z : X) : (T (s x (T y z)) y) = ((b y x)*(K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (s j (T y z)) y)) (e3 y x))) (e8812 y (b y x) z))
theorem e8814 [Identities X] (x y z u : X) : (T (s (T x y) (T (R x z x) u)) (R x z x)) = ((b x (L (T x y) z x))*(K u (R x z x))) :=
  (Eq.trans (e8813 (T x y) (R x z x) u) (congrArg (fun j : X => (j*(K u (R x z x)))) (e6709 x z y)))
theorem e8815 [Identities X] (x y z u : X) : (T (s (T x y) (T (R x z x) u)) (R x z x)) = ((b x (L (T x y) z x))*(K u x)) :=
  (Eq.trans (e8814 x y z u) (congrArg (fun j : X => ((b x (L (T x y) z x))*j)) (e3456 u x z)))
theorem e8816 [Identities X] (x y z u : X) : ((L (T x y) z u)*x) = (x*(L (T x y) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(L j z u))) (e407 x y))) (e77 x (T x y) z u)))
theorem e8817 [Identities X] (x y z u : X) : (T x (L (T x y) z u)) = x :=
  (e25 (L (T x y) z u) x x (e8816 x y z u))
theorem e8818 [Identities X] (x y z u w : X) : ((b x (L (T x y) z u))*(K w x)) = (b (T x w) (L (T x y) z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (L (T x y) z u))*(K w j))) (e8817 x y z u))) (e2843 x (L (T x y) z u) w))
theorem e8819 [Identities X] (x y z u : X) : (T (s (T x y) (T (R x z x) u)) (R x z x)) = (b (T x u) (L (T x y) z x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8815 x y z u))) (e8818 x y z x u))
theorem e8820 [Identities X] (x y z u : X) : (b (R (T x y) z x) (T x u)) = (b (T x y) (L (T x u) z x)) :=
  (Eq.trans (Eq.symm (e8810 x u z y)) (e8819 x u z y))
theorem e8821 [Identities X] (x y z : X) : (L (b (b x y) z) (b x y) (T x y)) = (b (s (x*y) x) ((T x y)*z)) :=
  (Eq.trans (e209 (b x y) z (T x y)) (congrArg (fun j : X => (b j ((T x y)*z))) (e2726 x y)))
theorem e8822 [Identities X] (x y z u : X) : (L (b ((K x y)*(a x z x)) u) (b x (R (T x y) z x)) (T x (R (T x y) z x))) = (b (s (x*(R (T x y) z x)) x) ((T x (R (T x y) z x))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b j u) (b x (R (T x y) z x)) (T x (R (T x y) z x)))) (e5449 x y z))) (e8821 x (R (T x y) z x) u))
theorem e8823 [Identities X] (x y z u : X) : (L (b ((K x y)*(a x z x)) u) ((K x y)*(a x z x)) (T x (R (T x y) z x))) = (b (s (x*(R (T x y) z x)) x) ((T x (R (T x y) z x))*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b ((K x y)*(a x z x)) u) j (T x (R (T x y) z x)))) (e5449 x y z))) (e8822 x y z u))
theorem e8824 [Identities X] (x y z u : X) : (b (s (x*(R (T x y) z x)) x) ((T x (R (T x y) z x))*u)) = (L (b ((K x y)*(a x z x)) u) ((K x y)*(a x z x)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b ((K x y)*(a x z x)) u) ((K x y)*(a x z x)) j)) (e5012 x y z x))) (e8823 x y z u)))
theorem e8825 [Identities X] (x y : X) : (x*(a x y x)) = (R x y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e5334 x y))) (e3 x (R x y x)))
theorem e8826 [Identities X] (x y z : X) : (b (R x y x) (x*(z*(a x y x)))) = (L (T z (a x y x)) (a x y x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(z*(a x y x))))) (e8825 x y))) (e151 x (a x y x) z))
theorem e8827 [Identities X] (x y z : X) : (L (T x (a y z y)) (a y z y) y) = (b (R y z y) ((R y z y)*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R y z y) j)) (e6108 y x z))) (e8826 y z x)))
theorem e8828 [Identities X] (x y z : X) : (L (T x (a y z y)) (a y z y) y) = x :=
  (Eq.trans (Eq.symm (Eq.symm (e8827 x y z))) (e9 (R y z y) x))
theorem e8829 [Identities X] (x y z : X) : (L x (a y z y) y) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (a y z y) y)) (e6354 x y z))) (e8828 x y z))
theorem e8830 [Identities X] (x y z u : X) : (L x (a y z y) (T y u)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j (T y u))) (e6324 y u z))) (e8829 x (T y u) z))
theorem e8831 [Identities X] (x y z u : X) : (((T x y)*(a x z x))*u) = ((T x y)*((a x z x)*u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (((T x y)*(a x z x))*j)) (e8830 u x z y))) (e37 (T x y) (a x z x) u))
theorem e8832 [Identities X] (x y z u : X) : ((T x y)*((a x z x)*u)) = ((R (T x y) z x)*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e5451 x y z))) (e8831 x y z u)))
theorem e8833 [Identities X] (x y z u : X) : (b (R (T x y) z x) (x*(((K x y)*(a x z x))*u))) = (L u (b x (R (T x y) z x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (T x y) z x) (x*(j*u)))) (e5449 x y z))) (e1253 (R (T x y) z x) x u))
theorem e8834 [Identities X] (x y z u : X) : (b (R (T x y) z x) (x*((K x y)*((a x z x)*u)))) = (L u (b x (R (T x y) z x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (T x y) z x) (x*j))) (e5377 x y z u))) (e8833 x y z u))
theorem e8835 [Identities X] (x y z u : X) : (b (R (T x y) z x) ((T x y)*((a x z x)*u))) = (L u (b x (R (T x y) z x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (T x y) z x) j)) (e2560 x y ((a x z x)*u)))) (e8834 x y z u))
theorem e8836 [Identities X] (x y z u : X) : (b (R (T x y) z x) ((R (T x y) z x)*u)) = (L u (b x (R (T x y) z x)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (R (T x y) z x) j)) (e8832 x y z u))) (e8835 x y z u))
theorem e8837 [Identities X] (x y z u : X) : (L x (b y (R (T y z) u y)) y) = x :=
  (Eq.trans (Eq.symm (e8836 y z u x)) (e9 (R (T y z) u y) x))
theorem e8838 [Identities X] (x y z u : X) : (L x ((K y z)*(a y u y)) y) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j y)) (e5449 y z u))) (e8837 x y z u))
theorem e8839 [Identities X] (x y z u : X) : (b (s (x*(R (T x y) z x)) x) ((T x (R (T x y) z x))*u)) = (b ((K x y)*(a x z x)) u) :=
  (Eq.trans (Eq.symm (Eq.symm (e8824 x y z u))) (e8838 (b ((K x y)*(a x z x)) u) x y z))
theorem e8840 [Identities X] (x y z u : X) : (b ((K x y)*(a x z x)) u) = (b (R (T x y) z x) (x*u)) :=
  (Eq.trans (Eq.symm (e8839 x y z u)) (e5944 x (R (T x y) z x) u))
theorem e8841 [Identities X] (x y z u w : X) : ((x*(b (T x y) z))*(R (b (x*(b (T x y) z)) (x*z)) u w)) = ((R (T x y) u w)*(x*(b (T x y) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(b (T x y) z))*(R j u w))) (e1044 x y z))) (e56 (x*(b (T x y) z)) (T x y) u w))
theorem e8842 [Identities X] (x y z u w : X) : (x*((b (T x y) z)*(R (b (b (T x y) z) z) u w))) = ((R (T x y) u w)*(x*(b (T x y) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8841 x y z u w)) (e285 x (b (T x y) z) z u w)))
theorem e8843 [Identities X] (x y z u w : X) : ((R (T x y) z u)*(x*(b (T x y) w))) = (x*((R (T x y) z u)*(b (T x y) w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e1367 (T x y) w z u))) (e8842 x y w z u)))
theorem e8844 [Identities X] (x y z u w : X) : ((T x y)*((R (T x y) z u)*(x*(b (T x y) w)))) = ((R (T x y) z u)*(x*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((R (T x y) z u)*j)) (e1043 x y w))) (e766 (T x y) z u (x*(b (T x y) w)))))
theorem e8845 [Identities X] (x y z u w : X) : ((T x y)*(x*((R (T x y) z u)*(b (T x y) w)))) = ((R (T x y) z u)*(x*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e8843 x y z u w))) (e8844 x y z u w))
theorem e8846 [Identities X] (x y z u w : X) : (x*((T x y)*((R (T x y) z u)*(b (T x y) w)))) = ((R (T x y) z u)*(x*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8845 x y z u w)) (e156 x y ((R (T x y) z u)*(b (T x y) w)))))
theorem e8847 [Identities X] (x y z u w : X) : ((R (T x y) z u)*(x*w)) = (x*((R (T x y) z u)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e6107 (T x y) z u w))) (e8846 x y z u w)))
theorem e8848 [Identities X] (x y z u w : X) : (b (R (T x y) z u) (x*w)) = (x*(b (R (T x y) z u) w)) :=
  (Eq.symm (e2 (R (T x y) z u) (b (R (T x y) z u) (x*w)) (x*((R (T x y) z u)*(b (R (T x y) z u) w))) (x*(b (R (T x y) z u) w)) (e415 (R (T x y) z u) x w (R (T x y) z u)) (e8847 x y z u (b (R (T x y) z u) w))))
theorem e8849 [Identities X] (x y z u : X) : (b ((K x y)*(a x z x)) u) = (x*(b (R (T x y) z x) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8840 x y z u))) (e8848 x y z x u))
theorem e8850 [Identities X] (x y z u : X) : (b ((a x y x)*(K x z)) u) = (x*(b (R (T x z) y x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j u)) (Eq.symm (e5398 x y (K x z))))) (e8849 x z y u))
theorem e8851 [Identities X] (x y z u w : X) : (x*(K (L x y (L x z u)) w)) = (T x w) :=
  (Eq.symm (Eq.trans (e2349 x w) (congrArg (fun j : X => (x*j)) (Eq.symm (e2985 x y z u w)))))
theorem e8852 [Identities X] (x y z u : X) : (s ((x*(K y z))*(K z u)) z) = (s (x*(K z u)) (T z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (e3028 x z u y))) (e5191 (x*(K z u)) y z))
theorem e8853 [Identities X] (x y z : X) : (s (x*(K y z)) y) = ((s x y)*(K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j y)) (e2443 x y z))) (e2645 (s x y) y z))
theorem e8854 [Identities X] (x y z u : X) : ((s (x*(K y z)) z)*(K z u)) = (s (x*(K z u)) (T z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8852 x y z u)) (e8853 (x*(K y z)) z u)))
theorem e8855 [Identities X] (x y z u : X) : (s (x*(K y z)) (T y u)) = ((s x (T y u))*(K y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K y z))) (e5191 x u y))) (e8854 x u y z)))
theorem e8856 [Identities X] (x y z u : X) : (b ((s x (T y z))*(K y u)) (x*(K y u))) = (T y z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(K y u)))) (e8855 x y u z))) (e97 (x*(K y u)) (T y z)))
theorem e8857 [Identities X] (x y z : X) : (b ((b x y)*(K x z)) (y*(K x z))) = (T x (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*(K x z)) (y*(K x z)))) (e451 y x))) (e8856 y x (b x y) z))
theorem e8858 [Identities X] (x y z u w : X) : (b ((a x y (L x z u))*(K (L x y (L x z u)) w)) (x*(K (L x y (L x z u)) w))) = (T (L x y (L x z u)) (b (L x y (L x z u)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*(K (L x y (L x z u)) w)) (x*(K (L x y (L x z u)) w)))) (e8431 x y z u))) (e8857 (L x y (L x z u)) x w))
theorem e8859 [Identities X] (x y z u w : X) : (b ((a x y (L x z u))*(K x w)) (x*(K (L x y (L x z u)) w))) = (T (L x y (L x z u)) (b (L x y (L x z u)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((a x y (L x z u))*j) (x*(K (L x y (L x z u)) w)))) (e2985 x y z u w))) (e8858 x y z u w))
theorem e8860 [Identities X] (x y z u w : X) : (T (L x y (L x z u)) (b (L x y (L x z u)) x)) = (b ((a x y (L x z u))*(K x w)) (T x w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((a x y (L x z u))*(K x w)) j)) (e8851 x y z u w))) (e8859 x y z u w)))
theorem e8861 [Identities X] (x y z : X) : (T (L x y z) (b (L x y z) x)) = (L x y z) :=
  (e1158 (L x y z) x (L x y z) (e5889 x y z))
theorem e8862 [Identities X] (x y z u w : X) : (b ((a x y (L x z u))*(K x w)) (T x w)) = (L x y (L x z u)) :=
  (Eq.trans (Eq.symm (e8860 x y z u w)) (e8861 x y (L x z u)))
theorem e8863 [Identities X] (x y z u w : X) : (L x y (L x z u)) = (b ((a x y x)*(K x w)) (T x w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (j*(K x w)) (T x w))) (e6099 x y z u))) (e8862 x y z u w)))
theorem e8864 [Identities X] (x y z u w : X) : (L x y (L x z u)) = (x*(b (R (T x w) y x) (T x w))) :=
  (Eq.trans (e8863 x y z u w) (e8850 x y w (T x w)))
theorem e8865 [Identities X] (x y z u w : X) : (L x y (L x z u)) = (x*(b (T x w) (L (T x w) y x))) :=
  (Eq.trans (e8864 x y z u w) (congrArg (fun j : X => (x*j)) (e8820 x w y w)))
theorem e8866 [Identities X] (x y z u : X) : (L x y (L x z u)) = (x*(b x (L x y x))) :=
  (Eq.trans (e8865 x y z u (1:X)) (congrArg (fun j : X => (x*j)) (e8781 x (1:X) y)))
theorem e8867 [Identities X] (x y z u : X) : (L x y (L x z u)) = (L x y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e8866 x y z u))) (e3 x (L x y x)))
theorem e8868 [Identities X] (x y z u w v5 : X) : (L (L x y z) u (L x w v5)) = (L (L x u x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e8867 x u w v5))) (e190 x u (L x w v5) y z)))
theorem e8869 [Identities X] (x y : X) : ((K x y)*(K y (x*y))) = (b y (L y x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e3050 y x)))) (e6696 x y))
theorem e8870 [Identities X] (x y z : X) : ((K x y)*((K y (x*y))*z)) = ((b y (L y x y))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (e8869 x y))) (e6137 x y (x*y) z)))
theorem e8871 [Identities X] (x y z : X) : ((K x y)*(b (a x y x) z)) = ((K x (x*y))*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (x*y))*j)) (e3 (a x y x) z))) (e5378 x y (b (a x y x) z))))
theorem e8872 [Identities X] (x y z : X) : ((K x y)*((K y (y*x))*z)) = (b (a y x y) z) :=
  (e2616 y x (b (a y x y) z) ((K y (y*x))*z) (e8871 y x z))
theorem e8873 [Identities X] (x y z : X) : ((K x y)*((K y (x*y))*z)) = (b (a y x y) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*(j*z))) (Eq.symm (e3050 y x)))) (e8872 x y z))
theorem e8874 [Identities X] (x y z : X) : ((b x (L x y x))*z) = (b (a x y x) z) :=
  (Eq.trans (Eq.symm (e8870 y x z)) (e8873 y x z))
theorem e8875 [Identities X] (x y z : X) : (b (b x (L x y x)) z) = ((a x y x)*z) :=
  (Eq.symm (e2 (b x (L x y x)) (b (b x (L x y x)) z) (b (a x y x) ((a x y x)*z)) ((a x y x)*z) (Eq.symm (e2177 (a x y x) z (b x (L x y x)))) (e8874 x y ((a x y x)*z))))
theorem e8876 [Identities X] (x y z : X) : (b (b x (L x y x)) z) = (z*(a x y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e8875 x y z))) (e5398 x y z))
theorem e8877 [Identities X] (x y z u w : X) : (b (b (L x y z) (L (L x u x) y z)) w) = (w*(a (L x y z) u (L x y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (b (L x y z) j) w)) (e8868 x y z u y z))) (e8876 (L x y z) u w))
theorem e8878 [Identities X] (x y z u w : X) : (x*(a (L y z u) w (L y z u))) = (b (b (a y w (L y z u)) (1:X)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e8779 y z u w))) (e8877 y z u w x)))
theorem e8879 [Identities X] (x y z u : X) : (a (L x y z) u (L x y z)) = (a x u (L x y z)) :=
  (e2 (1:X) (a x u (L x y z)) (b (b (a x u (L x y z)) (1:X)) (1:X)) (a (L x y z) u (L x y z)) (Eq.symm (e8463 x u y z (1:X))) (e8878 (1:X) x y z u))
theorem e8880 [Identities X] (x y z u : X) : (a (L x y z) u (L x y z)) = (a x u x) :=
  (Eq.trans (Eq.symm (Eq.symm (e8879 x y z u))) (e6099 x u y z))
theorem e8881 [Identities X] (x y z u : X) : (b ((s x y)*(R y z u)) (x*(R y z u))) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((s x y)*(R y z u)) (j*(R y z u)))) (e17 x y))) (e2316 (s x y) y z u))
theorem e8882 [Identities X] (x y z : X) : (b (x*(a y z y)) (x*(R y z y))) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (x*(R y z y)))) (e5439 x y z))) (e8881 x y z y))
theorem e8883 [Identities X] (x y z : X) : ((x*(a y z y))*y) = (x*(R y z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(a y z y))*j)) (e8882 x y z))) (e3 (x*(a y z y)) (x*(R y z y))))
theorem e8884 [Identities X] (x y z : X) : (((a x y x)*z)*x) = (z*(R x y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*x)) (Eq.symm (e5398 x y z)))) (e8883 z x y))
theorem e8885 [Identities X] (x y z : X) : ((x*y)*(a y z y)) = (x*(R y z y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R y z y))) (e15 x y))) (e5439 (x*y) y z)))
theorem e8886 [Identities X] (x y z : X) : (b (x*y) (x*(R y z y))) = (a y z y) :=
  (e117 (x*y) (a y z y) (x*(R y z y)) (e8885 x y z))
theorem e8887 [Identities X] (x y z : X) : (b (x*y) (x*(R y z y))) = (L (a y z y) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e5334 y z))) (e209 y (R y z y) x)))
theorem e8888 [Identities X] (x y z : X) : (L (a x y x) x z) = (a x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e8886 z x y)) (e8887 z x y)))
theorem e8889 [Identities X] (x y z : X) : (b x (((L y z x)*x)*z)) = (z*(T (R y x z) (x*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e169 y x z z x))) (e2649 x (R y x z) z))
theorem e8890 [Identities X] (x y z : X) : (b x (((L y z x)*x)*z)) = (z*(R (T y (x*z)) x z)) :=
  (Eq.trans (e8889 x y z) (congrArg (fun j : X => (z*j)) (Eq.symm (e55 y (x*z) x z))))
theorem e8891 [Identities X] (x y z : X) : (b x (b y (((L z x y)*y)*x))) = (R (T z (y*x)) y x) :=
  (e117 x (R (T z (y*x)) y x) (b y (((L z x y)*y)*x)) (Eq.symm (e8890 y z x)))
theorem e8892 [Identities X] (x y z : X) : (b x (b y (((a x z x)*y)*x))) = (R (T (a x z x) (y*x)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (b y ((j*y)*x)))) (e8888 x z y))) (e8891 x y (a x z x)))
theorem e8893 [Identities X] (x y z : X) : (R (T (a x y x) (z*x)) z x) = (b x (b z (z*(R x y x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (b z j))) (e8884 x y z))) (e8892 x z y)))
theorem e8894 [Identities X] (x y z : X) : (R (T (a x y x) (z*x)) z x) = (b x (R x y x)) :=
  (Eq.trans (e8893 x y z) (congrArg (fun j : X => (b x j)) (e9 z (R x y x))))
theorem e8895 [Identities X] (x y z : X) : (R (T (a x y x) (z*x)) z x) = (a x y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e8894 x y z))) (e5334 x y))
theorem e8896 [Identities X] (x y z : X) : (R (a x y x) z x) = (a x y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j z x)) (e5401 x y (z*x)))) (e8895 x y z))
theorem e8897 (x y z u : X) : (s ((x*(y*z))*(L u z y)) (y*(z*u))) = (R x (y*z) (L u z y)) :=
  (Eq.symm (Eq.trans (e48 x (y*z) (L u z y)) (congrArg (fun j : X => (s ((x*(y*z))*(L u z y)) j)) (e37 y z u))))
theorem e8898 [Identities X] (x y z u : X) : (s (((a (L x y z) u (L x y z))*(z*y))*(L x y z)) (z*(y*x))) = (a (L x y z) u (L x y z)) :=
  (Eq.trans (e8897 (a (L x y z) u (L x y z)) z y x) (e8896 (L x y z) u (z*y)))
theorem e8899 [Identities X] (x y z u : X) : (s ((x*y)*(R (L z y x) u (L z y x))) (x*(y*z))) = (a (L z y x) u (L z y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*(y*z)))) (e8884 (L z y x) u (x*y)))) (e8898 z y x u))
theorem e8900 [Identities X] (x y z u : X) : (s (x*(y*(R z u (L z y x)))) (x*(y*z))) = (a (L z y x) u (L z y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (x*(y*z)))) (e284 x y z u (L z y x)))) (e8899 x y z u))
theorem e8901 [Identities X] (x y z u : X) : (s (x*(y*(R z u z))) (x*(y*z))) = (a (L z y x) u (L z y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (x*(y*z)))) (e3573 y z u x))) (e8900 x y z u))
theorem e8902 [Identities X] (x y z : X) : ((x*(K y x))*(L y z y)) = ((L y z y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(L y z y))) (e2512 y z x))) (e2543 x (L y z y)))
theorem e8903 [Identities X] (x y z : X) : ((a x y x)*(K z (a x y x))) = (a x y x) :=
  (Eq.symm (e16 ((a x y x)*(K z (a x y x))) (L z (1:X) z) ((L z (1:X) z)*(a x y x)) (a x y x) (e8902 (a x y x) z (1:X)) (e5398 x y (L z (1:X) z))))
theorem e8904 [Identities X] (x y z u : X) : (s (x*(y*(a z u z))) (x*y)) = (L (a z u z) y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y x)) (e8903 z u (x*y)))) (e3958 (a z u z) x y)))
theorem e8905 [Identities X] (x y z u : X) : (s (x*(y*(R z u z))) (x*(y*z))) = (L (a z u z) (y*z) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*j) (x*(y*z)))) (e8885 y z u))) (e8904 x (y*z) z u))
theorem e8906 [Identities X] (x y z u : X) : (L (a x y x) (z*x) u) = (a (L x z u) y (L x z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8901 u z x y)) (e8905 u z x y)))
theorem e8907 [Identities X] (x y z u : X) : (a (L x (s y x) z) u (L x (s y x) z)) = (L (a x u x) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a x u x) j z)) (e17 y x))) (e8906 x u (s y x) z)))
theorem e8908 [Identities X] (x y z u : X) : (L (a x y x) z u) = (a x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e8880 x (s z x) u y)) (e8907 x z u y)))
theorem e8909 [Identities X] (x y z : X) : (b x (T (x*(T (s (x*y) x) z)) x)) = (s (T (x*(T y z)) x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j x) x)) (e174 x y z))) (e366 (T (s (x*y) x) z) x)))
theorem e8910 [Identities X] (x y z : X) : (s (T (x*(T y z)) x) x) = (T (s (T (x*y) x) x) z) :=
  (Eq.trans (Eq.symm (e8909 x y z)) (e1833 x (x*y) z))
theorem e8911 [Identities X] (x y z : X) : (b (x*y) (y*(s (T (z*(T x y)) z) z))) = (L (a z (T x y) z) (T x y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (y*j))) (Eq.symm (e7342 z (T x y))))) (e4679 x y (a z (T x y) z)))
theorem e8912 [Identities X] (x y z : X) : (b (x*y) (y*(T (s (T (z*x) z) z) y))) = (L (a z (T x y) z) (T x y) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (y*j))) (e8910 z x y))) (e8911 x y z))
theorem e8913 [Identities X] (x y z : X) : (L (a x (T y z) x) (T y z) z) = (b (y*z) ((s (T (x*y) x) x)*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (y*z) j)) (e23 z (s (T (x*y) x) x)))) (e8912 y z x)))
theorem e8914 [Identities X] (x y z : X) : (b (x*y) ((s (T (z*x) z) z)*y)) = (R (a z x z) x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*y) (j*y))) (Eq.symm (e7342 z x)))) (e6120 x y z x))
theorem e8915 [Identities X] (x y z : X) : (L (a x (T y z) x) (T y z) z) = (R (a x y x) y z) :=
  (Eq.trans (Eq.symm (Eq.symm (e8913 x y z))) (e8914 y z x))
theorem e8916 [Identities X] (x y z : X) : (R (a x (y*(K z y)) x) (y*(K z y)) z) = (L (a x y x) (T (y*(K z y)) z) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (a x j x) (T (y*(K z y)) z) z)) (e2592 y z))) (e8915 x (y*(K z y)) z)))
theorem e8917 [Identities X] (x y z : X) : (R (a x (y*(K z y)) x) (y*(K z y)) z) = (L (a x y x) y z) :=
  (Eq.trans (e8916 x y z) (congrArg (fun j : X => (L (a x y x) j z)) (e2592 y z)))
theorem e8918 [Identities X] (x y z : X) : (a x (y*(K z y)) x) = (L (a x y x) y z) :=
  (Eq.trans (Eq.symm (e6368 x (y*(K z y)) (y*(K z y)) z)) (e8917 x y z))
theorem e8919 [Identities X] (x y z : X) : (a x (y*(K z y)) x) = (a x y x) :=
  (Eq.trans (e8918 x y z) (e8908 x y y z))
theorem e8920 [Identities X] (x y z : X) : (a x (T y z) x) = (a x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j x)) (e2800 y z))) (e8919 x (T y z) z)))
theorem e8921 [Identities X] (x y z u : X) : (a x (R (s y z) z u) x) = (a x (b (z*u) (y*u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j x)) (e897 y z u))) (e8920 x (R (s y z) z u) (z*u))))
theorem e8922 [Identities X] (x y z u w : X) : (a x (R (s y z) u w) x) = (a x (R (b z y) u w) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j x)) (e133 y z u w))) (e8920 x (R (s y z) u w) z)))
theorem e8923 [Identities X] (x y z u : X) : (a x (R (b y z) y u) x) = (a x (b (y*u) (z*u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e8921 x z y u)) (e8922 x z y y u)))
theorem e8924 [Identities X] (x y z u : X) : (a x (b (y*z) (u*z)) x) = (a x (b y u) x) :=
  (Eq.trans (Eq.symm (e8923 x y u z)) (e7558 x (b y u) y z))
theorem e8925 [Identities X] (x y z : X) : (b (L x y x) (x*z)) = (z*(a x y x)) :=
  (Eq.trans (e674 x y x z) (e5395 x y z))
theorem e8926 [Identities X] (x y z : X) : ((L x y x)*(z*(a x y x))) = (x*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y x)*j)) (e8925 x y z))) (e3 (L x y x) (x*z)))
theorem e8927 [Identities X] (x y z : X) : (x*(s y (a x z x))) = ((L x z x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x z x)*j)) (e17 y (a x z x)))) (e8926 x z (s y (a x z x)))))
theorem e8928 [Identities X] (x y z : X) : ((L x y x)*(b x z)) = (s z (a x y x)) :=
  (Eq.symm (e2 x ((L x y x)*(b x z)) ((L x y x)*z) (s z (a x y x)) (e3884 x y x z) (e8927 x z y)))
theorem e8929 [Identities X] (x y z : X) : ((L x y x)*(b x z)) = ((s z x)*(L x y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L x y x))) (e2717 x z))) (e8902 (b x z) x y)))
theorem e8930 [Identities X] (x y z : X) : (b (s x y) ((L y z y)*(b y x))) = (L y z y) :=
  (e117 (s x y) (L y z y) ((L y z y)*(b y x)) (Eq.symm (e8929 y z x)))
theorem e8931 [Identities X] (x y z : X) : (b (s x y) (s x (a y z y))) = (L y z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) j)) (e8928 y z x))) (e8930 x y z))
theorem e8932 [Identities X] (x y z : X) : (b (s x y) (b (a y z y) x)) = (L y z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s x y) j)) (e5421 x y z))) (e8931 x y z))
theorem e8933 [Identities X] (x y z u w : X) : (L x (b (y*z) (u*z)) x) = (b (s w x) (b (a x (b y u) x) w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s w x) (b j w))) (e8924 x y z u))) (e8932 w x (b (y*z) (u*z)))))
theorem e8934 [Identities X] (x y z u : X) : (L x (b (y*z) (u*z)) x) = (L x (b y u) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e8933 x y z u (1:X)))) (e8932 (1:X) x (b y u)))
theorem e8935 [Identities X] (x y z u : X) : (L x (R y z u) x) = (L x (b z (z*y)) x) :=
  (Eq.trans (Eq.symm (e8412 x z u y)) (e8934 x z u (z*y)))
theorem e8936 [Identities X] (x y z u : X) : (L x (R y z u) x) = (L x y x) :=
  (Eq.trans (e8935 x y z u) (congrArg (fun j : X => (L x j x)) (e9 z y)))
theorem e8937 [Identities X] (x y z u : X) : (L x (b y (R y z u)) x) = (L x (a y z u) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e8403 x y z u)) (e8936 x (b y (R y z u)) y (z*u))))
theorem e8938 [Identities X] (x y : X) : (K (s x (s x y)) x) = (K y x) :=
  (Eq.trans (e4220 x (s x y)) (congrArg (fun j : X => (K j x)) (e97 x y)))
theorem e8939 [Identities X] (x y : X) : (b (s x (s x y)) (L y (b y x) y)) = (K (s x (s x y)) x) :=
  (Eq.symm (Eq.trans (e2348 (s x (s x y)) x) (congrArg (fun j : X => (b (s x (s x y)) j)) (e2256 x y))))
theorem e8940 [Identities X] (x y : X) : (K x y) = (b (s y (s y x)) (L x (b x y) x)) :=
  (Eq.symm (Eq.trans (e8939 y x) (e8938 y x)))
theorem e8941 [Identities X] (x y z u : X) : (b (s (x*(b y (R y z u))) (s (x*(b y (R y z u))) x)) (L x (b x (x*(b y (R y z u)))) x)) = (a (K x y) (z*y) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e7755 x y z u)) (e8940 x (x*(b y (R y z u))))))
theorem e8942 [Identities X] (x y z u : X) : (b (x*(K (b y (R y z u)) x)) (L x (b x (x*(b y (R y z u)))) x)) = (a (K x y) (z*y) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L x (b x (x*(b y (R y z u)))) x))) (e2346 x (b y (R y z u))))) (e8941 x y z u))
theorem e8943 [Identities X] (x y z u : X) : (b (x*(K (b y (R y z u)) x)) (L x (b y (R y z u)) x)) = (a (K x y) (z*y) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(K (b y (R y z u)) x)) (L x j x))) (e9 x (b y (R y z u))))) (e8942 x y z u))
theorem e8944 [Identities X] (x y z u : X) : (b (x*(K (b y (R y z u)) x)) (L x (a y z u) x)) = (a (K x y) (z*y) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(K (b y (R y z u)) x)) j)) (e8937 x y z u))) (e8943 x y z u))
theorem e8945 [Identities X] (x y z u : X) : ((K x (b y (R y z u)))*(b x (L x (a y z u) x))) = (a (K x y) (z*y) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e8944 x y z u)) (e7034 x (b y (R y z u)) (L x (a y z u) x))))
theorem e8946 [Identities X] (x y z u : X) : ((a (K x y) (z*y) u)*(b x (L x (a y z u) x))) = (a (K x y) (z*y) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x (L x (a y z u) x)))) (Eq.symm (e7760 x y z u)))) (e8945 x y z u))
theorem e8947 [Identities X] (x y z : X) : (x*(b y (L y z y))) = (b (a y z y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e5436 x y z)) (e6698 x y z)))
theorem e8948 [Identities X] (x y z u : X) : (b (a x (a y z u) x) (a (K x y) (z*y) u)) = (a (K x y) (z*y) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e8946 x y z u)) (e8947 (a (K x y) (z*y) u) x (a y z u))))
theorem e8949 [Identities X] (x y z u : X) : (b (a x (a y z u) x) (K x (a y z u))) = (a (K x y) (z*y) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (a x (a y z u) x) j)) (e8096 x y z u))) (e8948 x y z u))
theorem e8950 [Identities X] (x y z : X) : ((K x y)*(b x (L x z x))) = (b x (L (T x y) z x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e5405 x y z))) (e5228 x y (L x z x))))
theorem e8951 [Identities X] (x y z : X) : (b (a x y x) (K x z)) = (b x (L (T x z) y x)) :=
  (Eq.trans (Eq.symm (e8947 (K x z) x y)) (e8950 x z y))
theorem e8952 [Identities X] (x y z u : X) : (b x (L (T x (a y z u)) (a y z u) x)) = (a (K x y) (z*y) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e8949 x y z u)) (e8951 x (a y z u) (a y z u))))
theorem e8953 [Identities X] (x y : X) : (b x (L (T x y) y x)) = (K x (x*y)) :=
  (Eq.symm (Eq.trans (e2348 x (x*y)) (congrArg (fun j : X => (b x j)) (Eq.symm (e152 x y)))))
theorem e8954 [Identities X] (x y z u : X) : (K x (x*(a y z u))) = (a (K x y) (z*y) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e8952 x y z u)) (e8953 x (a y z u))))
theorem e8955 [Identities X] (x y z u : X) : (K x (x*(a y z u))) = (a (K x y) z u) :=
  (Eq.trans (Eq.symm (Eq.symm (e8954 x y z u))) (e8015 x y z u))
theorem e8956 [Identities X] (x y z u : X) : ((T x y)*(L (K y x) z u)) = (x*(a u z (K x y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e3071 x y z u))) (e2560 x y (L (K y x) z u))))
theorem e8957 [Identities X] (x y z u w v5 : X) : ((x*(K y z))*(L (K u y) w v5)) = (x*((K y z)*(L (K u y) w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*(L j w v5))) (e4610 u y z x))) (e213 x (K y z) (K u y) w v5))
theorem e8958 [Identities X] (x y z u w v5 : X) : ((x*(K y z))*((K z y)*(L (K u z) w v5))) = (x*(L (K u z) w v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(L (K u z) w v5))) (e2474 x y z))) (e8957 (x*(K y z)) z y u w v5)))
theorem e8959 [Identities X] (x y z u w : X) : ((x*(K y z))*(a u w (K z y))) = (x*(L (K y z) w u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(K y z))*j)) (e3071 z y w u))) (e8958 x y z y w u))
theorem e8960 [Identities X] (x y z u w : X) : ((x*(T y z))*(L (K z y) u w)) = ((x*y)*(a w u (K y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a w u (K y z)))) (e5592 x y z))) (e8959 (x*(T y z)) z y w u)))
theorem e8961 [Identities X] (x y z u w v5 : X) : ((x*(T y z))*(L (K u y) w v5)) = (x*((T y z)*(L (K u y) w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(T y z))*(L j w v5))) (e3589 u y z x))) (e213 x (T y z) (K u y) w v5))
theorem e8962 [Identities X] (x y z u w : X) : (x*((T y z)*(L (K z y) u w))) = ((x*y)*(a w u (K y z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8960 x y z u w)) (e8961 x y z z u w)))
theorem e8963 [Identities X] (x y z u w : X) : ((x*y)*(a z u (K y w))) = (x*(y*(a z u (K y w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e8956 y w u z))) (e8962 x y w u z)))
theorem e8964 [Identities X] (x y z u w : X) : (L (a x y (K z u)) z w) = (a x y (K z u)) :=
  (e230 w z (a x y (K z u)) (a x y (K z u)) (e8963 w z x y u))
theorem e8965 [Identities X] (x y z u w : X) : (a x y (a z u (K y w))) = (1:X) :=
  (e2736 (a z u (K y w)) y x (e8964 z u y w x))
theorem e8966 [Identities X] (x y z u : X) : (K ((b (L x y z) u)*(L x y z)) x) = (K u x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e7139 (L x y z) u))) (e2968 x y z (b (L x y z) u) ((b (L x y z) u)*(L x y z)))))
theorem e8967 [Identities X] (x y z u : X) : (K (x*(b (L x y z) u)) x) = (K u x) :=
  (Eq.trans (Eq.symm (e3597 (b (L x y z) u) x y z)) (e8966 x y z u))
theorem e8968 [Identities X] (x y z : X) : (K (b (b x y) z) x) = (K (b y (z*x)) x) :=
  (Eq.trans (Eq.symm (e3725 (b x y) x z)) (e8240 x y (z*x)))
theorem e8969 [Identities X] (x y z : X) : (K (b x ((b y z)*y)) y) = (K (b x z) y) :=
  (Eq.trans (Eq.symm (e8968 y x (b y z))) (e8240 y x z))
theorem e8970 [Identities X] (x y z : X) : (K (x*(b y (b x z))) x) = (K (b y z) x) :=
  (Eq.trans (Eq.symm (e3130 y (b x z) x)) (e8969 y x z))
theorem e8971 [Identities X] (x y z u : X) : (K (b (L x y z) u) x) = (K (b x u) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e8967 x y z (b x u))) (e8970 x (L x y z) u)))
theorem e8972 [Identities X] (x y z u : X) : (K (s x (L y z u)) y) = (K (b (L y z u) x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x (L y z u)) j)) (e3576 y z u))) (e2937 x (L y z u) y))
theorem e8973 [Identities X] (x y z u : X) : (K (s x (L y z u)) y) = (K (b y x) y) :=
  (Eq.trans (e8972 x y z u) (e8971 y z u x))
theorem e8974 [Identities X] (x y z : X) : (K x (s y (s y (y*z)))) = (K x (z*y)) :=
  (Eq.trans (e5184 x y (y*z)) (e4754 x y z))
theorem e8975 [Identities X] (x y z : X) : (T x (s y (s y (y*z)))) = (x*(K x (z*y))) :=
  (Eq.trans (e2349 x (s y (s y (y*z)))) (congrArg (fun j : X => (x*j)) (e8974 x y z)))
theorem e8976 [Identities X] (x y z : X) : (T x (s y (s y (y*z)))) = (T x (z*y)) :=
  (Eq.symm (Eq.trans (e2349 x (z*y)) (Eq.symm (e8975 x y z))))
theorem e8977 [Identities X] (x y z : X) : (T x (s y (s y z))) = (T x (T z y)) :=
  (Eq.trans (Eq.symm (e6798 x y z)) (e4929 x y z))
theorem e8978 [Identities X] (x y z : X) : (T x (T (y*z) y)) = (T x (z*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e8976 x y z)) (e8977 x y (y*z))))
theorem e8979 [Identities X] (x y z u w : X) : (L (a x (L y z u) x) (L y z u) w) = (a x (L (y*(K w y)) z u) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j x)) (e2791 y z u w))) (e8918 x (L y z u) w)))
theorem e8980 [Identities X] (x y z u : X) : (b x (T (x*(L (s (x*y) x) z u)) x)) = (s (T (x*(L y z u)) x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T j x) x)) (e78 x y z u))) (e366 (L (s (x*y) x) z u) x)))
theorem e8981 [Identities X] (x y z u : X) : (b x (T (x*(L (s y x) z u)) x)) = (L (s (T y x) x) z u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z u)) (e1830 x y))) (e4632 x (s y x) z u)))
theorem e8982 [Identities X] (x y z u : X) : (L (s (T (x*y) x) x) z u) = (s (T (x*(L y z u)) x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e8980 x y z u)) (e8981 x (x*y) z u)))
theorem e8983 (x y z u : X) : (b (x*(y*z)) ((x*y)*((L z y x)*u))) = (L u (L z y x) (x*y)) :=
  (Eq.symm (Eq.trans (e30 u (L z y x) (x*y)) (congrArg (fun j : X => (b j ((x*y)*((L z y x)*u)))) (e37 x y z))))
theorem e8984 [Identities X] (x y z u : X) : (b (x*(y*z)) ((x*y)*(s (T (u*(L z y x)) u) u))) = (L (a u (L z y x) u) (L z y x) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*z)) ((x*y)*j))) (Eq.symm (e7342 u (L z y x))))) (e8983 x y z (a u (L z y x) u)))
theorem e8985 [Identities X] (x y z u : X) : (b (x*(y*z)) ((x*y)*(L (s (T (u*z) u) u) y x))) = (L (a u (L z y x) u) (L z y x) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*z)) ((x*y)*j))) (Eq.symm (e8982 u z y x)))) (e8984 x y z u))
theorem e8986 [Identities X] (x y z u : X) : (L (a x (L y z u) x) (L y z u) (u*z)) = (b (u*(z*y)) (u*(z*(s (T (x*y) x) x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (u*(z*y)) j)) (e37 u z (s (T (x*y) x) x)))) (e8985 u z y x)))
theorem e8987 [Identities X] (x y z u : X) : (b (x*(y*z)) (x*(y*(s (T (u*z) u) u)))) = (a u (L (z*(K (x*y) z)) y x) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e8979 u z y x (x*y))) (e8986 u z y x)))
theorem e8988 [Identities X] (x y z u : X) : (b (x*(y*z)) (x*(y*(s (T (u*z) u) u)))) = (a u (s (x*(y*z)) (x*y)) u) :=
  (Eq.trans (e8987 x y z u) (congrArg (fun j : X => (a u j u)) (e3958 z x y)))
theorem e8989 [Identities X] (x y z u : X) : (L (L (a x y x) y z) (z*y) u) = (b (u*(z*y)) (u*(z*(s (T (x*y) x) x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (u*(z*y)) (u*(z*j)))) (Eq.symm (e7342 x y)))) (e1800 u z y (a x y x))))
theorem e8990 [Identities X] (x y z u : X) : (L (L (a x y x) y z) (z*y) u) = (a x (s (u*(z*y)) (u*z)) x) :=
  (Eq.trans (e8989 x y z u) (e8988 u z y x))
theorem e8991 [Identities X] (x y z u : X) : (L (a x y x) (z*y) u) = (a x (s (u*(z*y)) (u*z)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (z*y) u)) (e8908 x y y z))) (e8990 x y z u))
theorem e8992 [Identities X] (x y z : X) : (a x (s y z) x) = (a x (b z y) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j x)) (e2717 z y))) (e8919 x (b z y) z))
theorem e8993 [Identities X] (x y z u : X) : (L (a x y x) (z*y) u) = (a x (b (u*z) (u*(z*y))) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e8991 x y z u))) (e8992 x (u*(z*y)) (u*z)))
theorem e8994 [Identities X] (x y z u : X) : (L (a x y x) (z*y) u) = (a x (L y z u) x) :=
  (Eq.trans (e8993 x y z u) (congrArg (fun j : X => (a x j x)) (Eq.symm (e30 y z u))))
theorem e8995 [Identities X] (x y z u : X) : (a x (L y z u) x) = (a x y x) :=
  (Eq.trans (Eq.symm (e8994 x y z u)) (e8908 x y (z*y) u))
theorem e8996 [Identities X] (x y z u : X) : (R x (L y z u) x) = (x*(a x y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e8995 x y z u))) (e8825 x (L y z u))))
theorem e8997 [Identities X] (x y z u : X) : (R x (L y z u) x) = (R x y x) :=
  (Eq.trans (Eq.symm (Eq.symm (e8996 x y z u))) (e8825 x y))
theorem e8998 [Identities X] (x y z u : X) : ((T x (x*y))*(L (T y x) z u)) = ((L y z u)*(T x (x*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x (x*y))*(L j z u))) (e7582 y x))) (e77 (T x (x*y)) y z u))
theorem e8999 [Identities X] (x y z u : X) : ((K x (x*y))*((L y z u)*x)) = ((L y z u)*(T x (x*y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e7856 x (x*y) y z u))) (e8998 x y z u))
theorem e9000 [Identities X] (x y z u : X) : ((K (R x (L y z u) x) ((R x (L y z u) x)*y))*(T (x*(L y z u)) x)) = ((L y z u)*(T (R x (L y z u) x) ((R x (L y z u) x)*y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (R x (L y z u) x) ((R x (L y z u) x)*y))*j)) (e2315 (L y z u) x))) (e8999 (R x (L y z u) x) y z u))
theorem e9001 [Identities X] (x y z u : X) : ((L x y z)*(T (R u (L x y z) u) ((R u (L x y z) u)*x))) = ((K u (u*x))*(T (u*(L x y z)) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (u*(L x y z)) u))) (e7579 u (L x y z) (L x y z) x))) (e9000 u x y z)))
theorem e9002 [Identities X] (x y z u : X) : ((L x y z)*(T (R u (L x y z) u) ((R u (L x y z) u)*x))) = (T ((K u (u*x))*(u*(L x y z))) u) :=
  (Eq.symm (Eq.trans (e2887 u (u*x) (u*(L x y z))) (Eq.symm (e9001 x y z u))))
theorem e9003 [Identities X] (x y z u : X) : ((L x y z)*(T (R u (L x y z) u) ((R u (L x y z) u)*x))) = (T ((T u (u*x))*(L x y z)) u) :=
  (Eq.trans (e9002 x y z u) (congrArg (fun j : X => (T j u)) (e2577 u (u*x) (L x y z))))
theorem e9004 [Identities X] (x y z u : X) : ((L x y z)*(T (R u x u) ((R u (L x y z) u)*x))) = (T ((T u (u*x))*(L x y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*(T j ((R u (L x y z) u)*x)))) (e8997 u x y z))) (e9003 x y z u))
theorem e9005 [Identities X] (x y z u : X) : ((L x y z)*(T (R u x u) ((R u x u)*x))) = (T ((T u (u*x))*(L x y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*(T (R u x u) (j*x)))) (e8997 u x y z))) (e9004 x y z u))
theorem e9006 [Identities X] (x y z u : X) : ((L x y z)*(T (R u x u) (x*(R u x u)))) = (T ((T u (u*x))*(L x y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (Eq.symm (e2674 (R u x u) x)))) (e9005 x y z u))
theorem e9007 [Identities X] (x y z u : X) : ((L x y z)*(T (R u x u) (T (u*x) u))) = (T ((T u (u*x))*(L x y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*(T (R u x u) j))) (e2315 x u))) (e9006 x y z u))
theorem e9008 [Identities X] (x y z u : X) : ((L x y z)*(T (R u x u) (x*u))) = (T ((T u (u*x))*(L x y z)) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L x y z)*j)) (e8978 (R u x u) u x))) (e9007 x y z u))
theorem e9009 [Identities X] (x y z u : X) : (T ((T x (x*y))*(L y z u)) x) = ((L y z u)*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((L y z u)*j)) (e136 x y))) (e9008 y z u x)))
theorem e9010 [Identities X] (x y z u w : X) : (T ((T x y)*(L (b x z) u w)) x) = ((T x y)*(L (b x (T z x)) u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*j)) (e4631 x z u w))) (e7593 x y (L (b x z) u w))))
theorem e9011 [Identities X] (x y z u : X) : ((T x y)*(L (b (T x y) y) z u)) = (T (x*(L (b x y) z u)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(L (b x j) z u)) y)) (e15 y y))) (e1263 x y y z u)))
theorem e9012 [Identities X] (x y z u : X) : ((T x y)*(L (b x (T y x)) z u)) = (T (x*(L (b x y) z u)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((T x y)*(L j z u))) (e3836 x y))) (e9011 x y z u))
theorem e9013 [Identities X] (x y z u : X) : (T ((T x y)*(L (b x y) z u)) x) = (T (x*(L (b x y) z u)) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e9010 x y y z u))) (e9012 x y z u))
theorem e9014 [Identities X] (x y z u : X) : (T (x*(L (b x (x*y)) z u)) (x*y)) = (T ((T x (x*y))*(L y z u)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T ((T x (x*y))*(L j z u)) x)) (e9 x y))) (e9013 x (x*y) z u)))
theorem e9015 [Identities X] (x y z u : X) : (T ((T x (x*y))*(L y z u)) x) = (T (x*(L y z u)) (x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*(L j z u)) (x*y))) (e9 x y))) (e9014 x y z u)))
theorem e9016 [Identities X] (x y z u : X) : (T (x*(L y z u)) (x*y)) = ((L y z u)*(T x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9009 x y z u)) (e9015 x y z u)))
theorem e9017 [Identities X] (x y z u : X) : (b (x*(L y z u)) ((L y z u)*(T x y))) = (K (x*(L y z u)) (x*y)) :=
  (Eq.symm (Eq.trans (e2348 (x*(L y z u)) (x*y)) (congrArg (fun j : X => (b (x*(L y z u)) j)) (e9016 x y z u))))
theorem e9018 [Identities X] (x y z u : X) : (K (x*(L y z u)) (x*y)) = ((K x y)*(K (L y z u) x)) :=
  (Eq.trans (Eq.symm (e9017 x y z u)) (e6089 x (L y z u) y))
theorem e9019 [Identities X] (x y z u : X) : (K (x*(L y z u)) (x*y)) = (a u z (K x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9018 x y z u))) (e7497 x y z u))
theorem e9020 [Identities X] (x y z u : X) : (K x ((s x (L y z u))*y)) = (a u z (K (s x (L y z u)) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j ((s x (L y z u))*y))) (e17 x (L y z u)))) (e9019 (s x (L y z u)) y z u))
theorem e9021 [Identities X] (x y z : X) : (s (L x y z) x) = (b x (L x y z)) :=
  (e19 (b x (L x y z)) x (L x y z) (e6688 x y z))
theorem e9022 [Identities X] (x y z u : X) : (K x (b (s (L y z u) y) x)) = (K x ((s x (L y z u))*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e5365 x y z u))) (e5003 x y (L y z u))))
theorem e9023 [Identities X] (x y z u : X) : (K x (b (b y (L y z u)) x)) = (K x ((s x (L y z u))*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j x))) (e9021 y z u))) (e9022 x y z u))
theorem e9024 [Identities X] (x y z u : X) : (K x (b (L y z u) (y*x))) = (K x ((s x (L y z u))*y)) :=
  (Eq.trans (Eq.symm (e4217 x y (L y z u))) (e9023 x y z u))
theorem e9025 [Identities X] (x y z u : X) : (K x ((s x (L y z u))*y)) = (K x (y*(b (L y z u) x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e674 y z u x))) (e9024 x y z u)))
theorem e9026 [Identities X] (x y z u : X) : (K x (y*(b (L y z u) x))) = (a u z (K (s x (L y z u)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9020 x y z u)) (e9025 x y z u)))
theorem e9027 [Identities X] (x y z u : X) : (K x (y*(b (L y z u) x))) = (a u z (K (b y x) y)) :=
  (Eq.trans (e9026 x y z u) (congrArg (fun j : X => (a u z j)) (e8973 x y z u)))
theorem e9028 [Identities X] (x y z u : X) : (K x (y*(b (L y z u) x))) = (a u z (K x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9027 x y z u))) (e7526 u z y x))
theorem e9029 [Identities X] (x y z u : X) : (K x (y*(b (L y z u) x))) = (K x (x*(b (L y z u) y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e674 y z u x))) (e3382 x (L y z u) y))
theorem e9030 [Identities X] (x y z u : X) : (K x (x*(b (L y z u) y))) = (a u z (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9028 x y z u)) (e9029 x y z u)))
theorem e9031 [Identities X] (x y z u w : X) : (K (x*(b (L y z u) y)) x) = (s w ((a u z (K x y))*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s w (j*w))) (e9030 x y z u))) (e2831 w x (x*(b (L y z u) y)))))
theorem e9032 [Identities X] (x y z u w : X) : (s x ((a y z (K u w))*x)) = (a y z (K w u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e8539 y z w u x))) (e165 x (a y z (K w u))))
theorem e9033 [Identities X] (x y z u : X) : (K (x*(b (L y z u) y)) x) = (a u z (K y x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9031 x y z u (1:X)))) (e9032 (1:X) u z x y))
theorem e9034 [Identities X] (x y z u w v5 : X) : (a x y (K (b (L z u w) z) v5)) = (a x y (a w u (K z v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e9033 v5 z u w))) (e7527 x y v5 (b (L z u w) z))))
theorem e9035 [Identities X] (x y z u : X) : (L (K (b (b (x*y) (x*(y*z))) z) u) z (x*y)) = (K (a x y z) u) :=
  (Eq.trans (e3699 (b (x*y) (x*(y*z))) z u (x*y)) (congrArg (fun j : X => (K j u)) (Eq.symm (e5843 x y z))))
theorem e9036 [Identities X] (x y z u : X) : (L (K (b (L x y z) x) u) x (z*y)) = (K (a z y x) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K (b j x) u) x (z*y))) (Eq.symm (e30 x y z)))) (e9035 z y x u))
theorem e9037 [Identities X] (x y z u : X) : ((K (a x y z) u)*(a (x*y) z (K (b (L z y x) z) u))) = (K (b (L z y x) z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(a (x*y) z (K (b (L z y x) z) u)))) (e9036 z y x u))) (e7214 (b (L z y x) z) u z (x*y)))
theorem e9038 [Identities X] (x y z u : X) : ((K (a x y z) u)*(a (x*y) z (a x y (K z u)))) = (K (b (L z y x) z) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (a x y z) u)*j)) (e9034 (x*y) z z y x u))) (e9037 x y z u))
theorem e9039 [Identities X] (x y z u : X) : (K (b (L x y z) x) u) = ((K (a z y x) u)*(1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (a z y x) u)*j)) (e8965 (z*y) x z y u))) (e9038 z y x u)))
theorem e9040 [Identities X] (x y z u : X) : (K (b (L x y z) x) u) = (K (a z y x) u) :=
  (Eq.symm (e111 (K (a z y x) u) (K (b (L x y z) x) u) (Eq.symm (e9039 x y z u))))
theorem e9041 [Identities X] (x y z u w : X) : (K x (b (L y z u) y)) = (s w ((K (a u z y) x)*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s w (j*w))) (e9040 y z u x))) (e2831 w (b (L y z u) y) x)))
theorem e9042 [Identities X] (x y z u : X) : (K x (b (L y z u) y)) = (K x (a u z y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9041 x y z u (1:X)))) (e2831 (1:X) (a u z y) x))
theorem e9043 [Identities X] (x y z u : X) : (T x (b (L y z u) y)) = (x*(K x (a u z y))) :=
  (Eq.trans (e2349 x (b (L y z u) y)) (congrArg (fun j : X => (x*j)) (e9042 x y z u)))
theorem e9044 [Identities X] (x y z u : X) : (T x (b (L y z u) y)) = (T x (a u z y)) :=
  (Eq.symm (Eq.trans (e2349 x (a u z y)) (Eq.symm (e9043 x y z u))))
theorem e9045 [Identities X] (x y z u : X) : (a x (b (L y z u) y) x) = (a x (a u z y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j x)) (Eq.symm (e5844 u z y)))) (e8995 x (b (L y z u) y) (b (u*z) (u*(z*y))) (u*z))))
theorem e9046 [Identities X] (x y : X) : (b (a x y x) x) = (L x y x) :=
  (Eq.symm (Eq.trans (Eq.symm (e8217 (K (1:X) (b (1:X) (1:X))) x y)) (e1869 (1:X) (a x y x) x)))
theorem e9047 [Identities X] (x y z u : X) : (L x (b (L y z u) y) x) = (b (a x (a u z y) x) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j x)) (e9045 x y z u))) (e9046 x (b (L y z u) y))))
theorem e9048 [Identities X] (x y z u : X) : (L x (b (L y z u) y) x) = (L x (a u z y) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e9047 x y z u))) (e9046 x (a u z y)))
theorem e9049 [Identities X] (x y z u : X) : (b (s (x*(b (L y z u) y)) (s (x*(b (L y z u) y)) x)) (L x (b x (x*(b (L y z u) y))) x)) = (a u z (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9030 x y z u)) (e8940 x (x*(b (L y z u) y)))))
theorem e9050 [Identities X] (x y z u : X) : (b (x*(K (b (L y z u) y) x)) (L x (b x (x*(b (L y z u) y))) x)) = (a u z (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (L x (b x (x*(b (L y z u) y))) x))) (e2346 x (b (L y z u) y)))) (e9049 x y z u))
theorem e9051 [Identities X] (x y z u : X) : (b (x*(K (b (L y z u) y) x)) (L x (b (L y z u) y) x)) = (a u z (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(K (b (L y z u) y) x)) (L x j x))) (e9 x (b (L y z u) y)))) (e9050 x y z u))
theorem e9052 [Identities X] (x y z u : X) : (b (x*(K (b (L y z u) y) x)) (L x (a u z y) x)) = (a u z (K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(K (b (L y z u) y) x)) j)) (e9048 x y z u))) (e9051 x y z u))
theorem e9053 [Identities X] (x y z u : X) : ((K x (b (L y z u) y))*(b x (L x (a u z y) x))) = (a u z (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9052 x y z u)) (e7034 x (b (L y z u) y) (L x (a u z y) x))))
theorem e9054 [Identities X] (x y z u : X) : (b x (L (T x (b (L y z u) y)) (a u z y) x)) = (a u z (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9053 x y z u)) (e8950 x (b (L y z u) y) (a u z y))))
theorem e9055 [Identities X] (x y z u : X) : (b x (L (T x (a y z u)) (a y z u) x)) = (a y z (K x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (L j (a y z u) x))) (e9044 x u z y))) (e9054 x u z y))
theorem e9056 [Identities X] (x y z u : X) : (K x (x*(a y z u))) = (a y z (K x u)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9055 x y z u)) (e8953 x (a y z u))))
theorem e9057 [Identities X] (x y z u : X) : (a (K x y) z u) = (a y z (K x u)) :=
  (Eq.trans (Eq.symm (e8955 x y z u)) (e9056 x y z u))
theorem e9058 [Identities X] (x y z u w v5 : X) : ((x*((K y z)*(R (K z u) w v5)))*((K z y)*(R (K u z) w v5))) = x :=
  (Eq.trans (Eq.symm (e4834 (x*((K y z)*(R (K z u) w v5))) y z u w v5)) (e15 x ((K y z)*(R (K z u) w v5))))
theorem e9059 [Identities X] (x y z u w : X) : ((x*(a (K y z) u w))*((K y z)*(R (K z y) u w))) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*((K y z)*(R (K z y) u w)))) (e7452 z y u w))) (e9058 x z y z u w))
theorem e9060 [Identities X] (x y z u w : X) : ((x*(a (K y z) u w))*(a (K z y) u w)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*(a (K y z) u w))*j)) (e7452 y z u w))) (e9059 x y z u w))
theorem e9061 [Identities X] (x y z u w : X) : (b (x*(a (K y z) u w)) x) = (a (K z y) u w) :=
  (e117 (x*(a (K y z) u w)) (a (K z y) u w) x (e9060 x y z u w))
theorem e9062 [Identities X] (x y z u w v5 : X) : (b ((T x (b x y))*(a (K z u) w v5)) (b (b x y) y)) = (a (K u z) w v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (b x y) y))) (Eq.symm (e1840 x y (a (K z u) w v5))))) (e9061 (b (b x y) y) z u w v5))
theorem e9063 [Identities X] (x y z u w v5 : X) : (b ((T x (b x y))*(a z u (K w v5))) (b (b x y) y)) = (a (K z w) u v5) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b ((T x (b x y))*j) (b (b x y) y))) (e9057 w z u v5))) (e9062 x y w z u v5))
theorem e9064 [Identities X] (x y z u w v5 : X) : (b ((T x (b x y))*(a z u (K w v5))) (b (b x y) y)) = (a z u (K v5 w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (b (b x y) y))) (e4622 (T x (b x y)) z u v5 w))) (e6881 x y (a z u (K v5 w))))
theorem e9065 [Identities X] (x y z u : X) : (a (K x y) z u) = (a x z (K u y)) :=
  (Eq.trans (Eq.symm (e9063 (1:X) (1:X) x z y u)) (e9064 (1:X) (1:X) x z y u))
theorem e9066 [Identities X] (x y z u : X) : (a x y (K z u)) = (a u y (K x z)) :=
  (Eq.trans (Eq.symm (e9065 x u y z)) (e9057 x u y z))
theorem e9067 [Identities X] (x y z : X) : (a (b x (1:X)) x (K y z)) = (1:X) :=
  (Eq.trans (Eq.symm (Eq.symm (e9066 (b x (1:X)) x y z))) (e8284 z x y))
theorem e9068 [Identities X] (x y z : X) : (L (K x y) z (b z (1:X))) = (K x y) :=
  (e265 (b z (1:X)) z (K x y) (e9067 z x y))
theorem e9069 [Identities X] (x y z : X) : ((s (1:X) x)*(x*(K y z))) = (K y z) :=
  (Eq.trans (e2066 x (K y z)) (e9068 y z x))
theorem e9070 [Identities X] (x y z u : X) : (b (s (1:X) x) (K y z)) = (x*u) → (K y z) = u :=
  fun h1 => (Eq.symm (e2614 (s (1:X) x) x (K y z) u (Eq.trans (congrArg (fun j : X => (b (s (1:X) x) j)) (e9069 x y z)) h1)))
theorem e9071 [Identities X] (x y z : X) : (b (b x (1:X)) (b x (T (x*y) z))) = (T (b (b x (1:X)) y) z) :=
  (e117 (b x (1:X)) (T (b (b x (1:X)) y) z) (b x (T (x*y) z)) (e248 x y z))
theorem e9072 [Identities X] (x y z : X) : (K x (L y z (b z (1:X)))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (e9068 x y z)) (e3793 x y z (b z (1:X)))))
theorem e9073 [Identities X] (x y z : X) : (K x (b (b y (1:X)) z)) = (K x (y*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7104 y z))) (e9072 x (b (b y (1:X)) z) (b y (1:X)))))
theorem e9074 [Identities X] (x y z : X) : (b (s (1:X) x) (K y z)) = (x*(K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (e9068 y z x))) (e7616 x (K y z)))
theorem e9075 [Identities X] (x y z u : X) : (b (s (1:X) x) (K y (z*u))) = (x*(K y (b (b z (1:X)) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) j)) (e9073 y z u))) (e9074 x y (b (b z (1:X)) u)))
theorem e9076 [Identities X] (x y z u : X) : (x*(K y (b (b z (1:X)) (b z u)))) = (b (s (1:X) x) (K y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (1:X) x) (K y j))) (e3 z u))) (e9075 x y z (b z u))))
theorem e9077 [Identities X] (x y z u w : X) : (b (s (1:X) x) (K y (T (z*u) w))) = (x*(K y (T (b (b z (1:X)) u) w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(K y j))) (e9071 z u w))) (e9076 x y z (T (z*u) w))))
theorem e9078 [Identities X] (x y z u : X) : (K x (T (b (b y (1:X)) z) u)) = (K x (T (y*z) u)) :=
  (Eq.symm (e9070 (1:X) x (T (y*z) u) (K x (T (b (b y (1:X)) z) u)) (e9077 (1:X) x y z u)))
theorem e9079 [Identities X] (x y z u : X) : (K x (b (1:X) ((b (y*(T z u)) y)*x))) = (K x (T ((b (y*z) y)*x) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e7301 x y z u))) (e9078 x (b (y*z) y) x u))
theorem e9080 [Identities X] (x y z u : X) : (K x (T ((b (y*z) y)*x) u)) = (K x ((b (y*(T z u)) y)*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10 ((b (y*(T z u)) y)*x)))) (e9079 x y z u)))
theorem e9081 [Identities X] (x y z u : X) : (K x (T ((b (y*z) y)*x) u)) = (K x (x*(b (y*(T z u)) y))) :=
  (Eq.trans (Eq.symm (Eq.symm (e9080 x y z u))) (e3050 x (b (y*(T z u)) y)))
theorem e9082 [Identities X] (x y z : X) : (K x (x*(b (y*z) y))) = (K x (b z x)) :=
  (Eq.trans (Eq.symm (e3382 x (y*z) y)) (e7194 x y z))
theorem e9083 [Identities X] (x y z u : X) : (K x (T ((b (y*z) y)*x) u)) = (K x (b (T z u) x)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9081 x y z u))) (e9082 x y (T z u)))
theorem e9084 [Identities X] (x y z u : X) : (K x (T ((b (y*z) y)*x) u)) = (K x (T (b z x) u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9083 x y z u))) (e7190 x z u))
theorem e9085 [Identities X] (x y z u : X) : (K x (T (b (b y z) x) u)) = (K x (T ((b z y)*x) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T ((b j y)*x) u))) (e3 y z))) (e9084 x y (b y z) u)))
theorem e9086 [Identities X] (x y z : X) : (K x (T ((b y z)*x) z)) = (K x (b (s y z) x)) :=
  (Eq.trans (Eq.symm (e9085 x z y z)) (e6431 x z y))
theorem e9087 [Identities X] (x y : X) : (K x (x*(s y x))) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e17 y x))) (e3050 x (s y x))))
theorem e9088 [Identities X] (x y z : X) : (K x (T (y*x) z)) = (K x (T (x*y) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8194 x y z))) (e9087 x (T (y*x) z))))
theorem e9089 [Identities X] (x y z : X) : (K x (T (x*(b y z)) z)) = (K x (b (s y z) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9086 x y z)) (e9088 x (b y z) z)))
theorem e9090 [Identities X] (x y z u : X) : (T x (L (y*(K x y)) z u)) = (T x (L y z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (L j z u))) (e2592 y x))) (e6834 x (y*(K x y)) z u)))
theorem e9091 [Identities X] (x y z : X) : (b (x*(T y z)) ((x*y)*z)) = (T z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*y)*z))) (e2442 x y z))) (e3030 (x*y) y z))
theorem e9092 [Identities X] (x y z : X) : (b (x*(T y (L z y x))) (x*(y*z))) = (T (L z y x) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(T y (L z y x))) j)) (e37 x y z))) (e9091 x y (L z y x)))
theorem e9093 [Identities X] (x y z : X) : (b (x*(T y (L z y x))) (x*(y*z))) = (L (T z y) y x) :=
  (Eq.symm (Eq.trans (e41 z y y x) (Eq.symm (e9092 x y z))))
theorem e9094 [Identities X] (x y z : X) : (b (x*(T y (L (z*(K y z)) y x))) (x*(y*(z*(K y z))))) = (L z y x) :=
  (Eq.trans (e9093 x y (z*(K y z))) (congrArg (fun j : X => (L j y x)) (e2592 z y)))
theorem e9095 [Identities X] (x y z : X) : (b (x*(T y (L z y x))) (x*(y*(z*(K y z))))) = (L z y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*j) (x*(y*(z*(K y z)))))) (e9090 y z y x))) (e9094 x y z))
theorem e9096 [Identities X] (x y z : X) : (b (x*(T y (L z y x))) (x*((T y z)*z))) = (L z y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(T y (L z y x))) (x*j))) (e4901 y z))) (e9095 x y z))
theorem e9097 [Identities X] (x y z : X) : (L x y z) = (b (z*(T y x)) (z*((T y x)*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (z*j) (z*((T y x)*x)))) (e3035 y x z))) (e9096 z y x)))
theorem e9098 [Identities X] (x y z : X) : (L x (T y x) z) = (L x y z) :=
  (Eq.trans (e30 x (T y x) z) (Eq.symm (e9097 x y z)))
theorem e9099 [Identities X] (x y z : X) : (L x (s y x) z) = (L x (b x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j z)) (e43 y x))) (e9098 x (s y x) z)))
theorem e9100 (x y z : X) : (L x (s (b y z) x) y) = (b (y*(s (b y z) x)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j (s (b y z) x) y)) (e97 (b y z) x))) (e212 (s (b y z) x) y z))
theorem e9101 [Identities X] (x y z : X) : (L x (b x (b y z)) y) = (b (y*(s (b y z) x)) z) :=
  (Eq.trans (Eq.symm (e9099 x (b y z) y)) (e9100 x y z))
theorem e9102 [Identities X] (x y z u : X) : ((K x (L y z u))*(K y x)) = (a u (z*x) (K y x)) :=
  (Eq.trans (e7210 x y z u) (Eq.symm (e7499 u z x y)))
theorem e9103 [Identities X] (x y z u : X) : (K x (L y (z*x) u)) = (K x (L y z u)) :=
  (Eq.symm (e16 (K x (L y (z*x) u)) (K y x) (a u (z*x) (K y x)) (K x (L y z u)) (e7210 x y (z*x) u) (e9102 x y z u)))
theorem e9104 [Identities X] (x y z u : X) : (K (b x y) (L z y u)) = (K (b x y) (L z x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x y) (L z j u))) (e3 x y))) (e9103 (b x y) z x u))
theorem e9105 [Identities X] (x y z u : X) : (K (b (b x (b y z)) u) (L x u y)) = (K (b (b x (b y z)) u) (b (y*(s (b y z) x)) z)) :=
  (Eq.trans (e9104 (b x (b y z)) u x y) (congrArg (fun j : X => (K (b (b x (b y z)) u) j)) (e9101 x y z)))
theorem e9106 [Identities X] (x y z : X) : (K (b x (b y z)) y) = (K (b y (b x z)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (b y j)) y)) (e3 x z))) (e3013 x y (b x z)))
theorem e9107 [Identities X] (x y z : X) : (K (b x (b (b x y) z)) x) = (K (b y z) x) :=
  (Eq.trans (Eq.symm (e9106 (b x y) x z)) (e8240 x y z))
theorem e9108 [Identities X] (x y z u : X) : (K (b (L x y z) (b (b x (s (1:X) (L x y z))) u)) (L x y z)) = (K (b (s (1:X) x) u) (L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (L x y z) (b j u)) (L x y z))) (e3447 x y z))) (e9107 (L x y z) (s (1:X) x) u))
theorem e9109 [Identities X] (x y z : X) : (K (L x y z) y) = (K x y) :=
  (Eq.trans (e3021 x y z) (e3020 x y z))
theorem e9110 [Identities X] (x y z u : X) : (K (b (x*(y*z)) ((x*y)*u)) (L z y x)) = (K (b (L z y x) u) (L z y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (L z y x))) (e3506 z y x u))) (e9109 (b (L z y x) u) (L z y x) (x*y)))
theorem e9111 [Identities X] (x y z u w v5 : X) : (b (L (T x (b (y*z) (b x u))) w v5) (L x w v5)) = (K (b (y*(z*x)) u) (L x w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j w v5) (L x w v5))) (e3505 x y z u))) (e6385 x (b (y*(z*x)) u) w v5))
theorem e9112 [Identities X] (x y z u w v5 : X) : (K (b (x*(y*z)) u) (L z w v5)) = (K (b (x*y) (b z u)) (L z w v5)) :=
  (Eq.trans (Eq.symm (e9111 z x y u w v5)) (e6385 z (b (x*y) (b z u)) w v5))
theorem e9113 [Identities X] (x y z u : X) : (K (b (x*y) (b z ((x*y)*u))) (L z y x)) = (K (b (L z y x) u) (L z y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9110 x y z u)) (e9112 x y z ((x*y)*u) y x)))
theorem e9114 [Identities X] (x y z u w : X) : (L (K x y) ((T y z)*u) w) = (K x (L y ((K y z)*u) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x y) j w)) (e2560 y z u))) (e2771 x y ((K y z)*u) w))
theorem e9115 [Identities X] (x y z u w : X) : (L (K x y) ((T y z)*u) w) = (K x (L y u w)) :=
  (Eq.trans (e9114 x y z u w) (e2767 x y z u w))
theorem e9116 [Identities X] (x y z u w v5 : X) : (L (K x (L y x z)) ((T y u)*w) v5) = (K (L x y z) (L y w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j ((T y u)*w) v5)) (e3021 x y z))) (e9115 (L x y z) y u w v5))
theorem e9117 [Identities X] (x y z u w v5 : X) : (L (K x y) ((T y z)*u) w) = (K (L x y v5) (L y u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j ((T y z)*u) w)) (e3020 x y v5))) (e9116 x y v5 z u w))
theorem e9118 [Identities X] (x y z u w : X) : (K (L x y z) (L y u w)) = (K x (L y u w)) :=
  (Eq.trans (Eq.symm (e9117 x y (1:X) u w z)) (e9115 x y (1:X) u w))
theorem e9119 [Identities X] (x y z u w : X) : (K (L (b x y) x z) (L x u w)) = (K (b z (b x (z*y))) (L x u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (L x u w))) (Eq.symm (e209 x y z)))) (e6380 z x (z*y) u w))
theorem e9120 [Identities X] (x y z u w : X) : (K (b x (b y (x*z))) (L y u w)) = (K (b y z) (L y u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9118 (b y z) y x u w)) (e9119 y z x u w)))
theorem e9121 [Identities X] (x y z u : X) : (K (b (L x y z) u) (L x y z)) = (K (b x u) (L x y z)) :=
  (Eq.trans (Eq.symm (e9113 z y x u)) (e9120 (z*y) x u y z))
theorem e9122 [Identities X] (x y z u : X) : (K (b x (b (b x (s (1:X) (L x y z))) u)) (L x y z)) = (K (b (s (1:X) x) u) (L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9108 x y z u)) (e9121 x y z (b (b x (s (1:X) (L x y z))) u))))
theorem e9123 [Identities X] (x y z : X) : (L (s (b (s x y) z) y) y (s x y)) = (s (y*(b x z)) y) :=
  (Eq.trans (e2081 (s x y) z y) (congrArg (fun j : X => (s (y*(b j z)) y)) (e17 x y)))
theorem e9124 [Identities X] (x y z u w : X) : (K (s (b (s x y) z) y) (L y u w)) = (K (s (y*(b x z)) y) (L y u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (L y u w))) (e9123 x y z))) (e9118 (s (b (s x y) z) y) y (s x y) u w)))
theorem e9125 [Identities X] (x y z u : X) : (K (s x y) (L y z u)) = (K (b y x) (L y z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x y) j)) (e3575 y z u))) (e2937 x y (L y z u)))
theorem e9126 [Identities X] (x y z u w : X) : (K (s (b (s x y) z) y) (L y u w)) = (K (b y (y*(b x z))) (L y u w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9124 x y z u w))) (e9125 (y*(b x z)) y u w))
theorem e9127 [Identities X] (x y z u w : X) : (K (s (b (s x y) z) y) (L y u w)) = (K (b x z) (L y u w)) :=
  (Eq.trans (e9126 x y z u w) (congrArg (fun j : X => (K j (L y u w))) (e9 y (b x z))))
theorem e9128 [Identities X] (x y z u w : X) : (K (b x (b (s y x) z)) (L x u w)) = (K (b y z) (L x u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9127 y x z u w)) (e9125 (b (s y x) z) x u w)))
theorem e9129 [Identities X] (x y z u : X) : (T x (b y (b (s z x) u))) = (T x (b y (b (b x z) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T x (b y j))) (e2904 x z u))) (e3469 x y (b x z) (b (b x z) u)))
theorem e9130 [Identities X] (x y z u w v5 : X) : (b (L (T x (b y (b (b x z) u))) w v5) (L x w v5)) = (K (b y (b (s z x) u)) (L x w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j w v5) (L x w v5))) (e9129 x y z u))) (e6385 x (b y (b (s z x) u)) w v5))
theorem e9131 [Identities X] (x y z u w v5 : X) : (K (b x (b (s y z) u)) (L z w v5)) = (K (b x (b (b z y) u)) (L z w v5)) :=
  (Eq.trans (Eq.symm (e9130 z x y u w v5)) (e6385 z (b x (b (b z y) u)) w v5))
theorem e9132 [Identities X] (x y z u w : X) : (K (b x (b (b x y) z)) (L x u w)) = (K (b y z) (L x u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9128 x y z u w)) (e9131 x y x z u w)))
theorem e9133 [Identities X] (x y z u : X) : (K (b (s (1:X) (L x y z)) u) (L x y z)) = (K (b (s (1:X) x) u) (L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9122 x y z u)) (e9132 x (s (1:X) (L x y z)) u y z)))
theorem e9134 [Identities X] (x y : X) : (K (b (s (1:X) x) y) x) = (K (b (b x (1:X)) y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e1984 x y))) (e3291 x (b (s (1:X) x) y))))
theorem e9135 [Identities X] (x y : X) : (K (b (s (1:X) x) y) x) = (K (x*y) x) :=
  (Eq.trans (e9134 x y) (e3113 x y))
theorem e9136 [Identities X] (x y z u : X) : (K ((L x y z)*u) (L x y z)) = (K (b (s (1:X) x) u) (L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9133 x y z u)) (e9135 (L x y z) u)))
theorem e9137 [Identities X] (x y z u : X) : (K (x*(L y z u)) (L y z u)) = (K (b (s (1:X) y) x) (L y z u)) :=
  (Eq.trans (e5463 x (L y z u)) (e9136 y z u x))
theorem e9138 [Identities X] (x y z u w : X) : (b (L (T x (b y (z*x))) u w) (L x u w)) = (K (b (s y x) z) (L x u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j u w) (L x u w))) (e3487 x y z))) (e6385 x (b (s y x) z) u w))
theorem e9139 [Identities X] (x y z u w : X) : (K (b (s x y) z) (L y u w)) = (K (b x (z*y)) (L y u w)) :=
  (Eq.trans (Eq.symm (e9138 y x z u w)) (e6385 y (b x (z*y)) u w))
theorem e9140 [Identities X] (x y z u : X) : (K (x*(L y z u)) (L y z u)) = (K (b (1:X) (x*y)) (L y z u)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9137 x y z u))) (e9139 (1:X) y x z u))
theorem e9141 [Identities X] (x y z u : X) : (K (x*(L y z u)) (L y z u)) = (K (x*y) (L y z u)) :=
  (Eq.trans (e9140 x y z u) (congrArg (fun j : X => (K j (L y z u))) (e10 (x*y))))
theorem e9142 [Identities X] (x y z u : X) : ((L x y z)*(b x (b (L x y z) u))) = (b x u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e3 (L x y z) u))) (e7468 x y z (b (L x y z) u))))
theorem e9143 [Identities X] (x y z u : X) : (b (L x y z) (b x u)) = (b x (b (L x y z) u)) :=
  (e117 (L x y z) (b x (b (L x y z) u)) (b x u) (e9142 x y z u))
theorem e9144 [Identities X] (x y z u w : X) : (K (b (L x y z) (b (b x (b (L x y z) u)) w)) (L x y z)) = (K (b (b x u) w) (L x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b (L x y z) (b j w)) (L x y z))) (e9143 x y z u))) (e9107 (L x y z) (b x u) w))
theorem e9145 [Identities X] (x y z u w : X) : (K (b x (b (b x (b (L x y z) u)) w)) (L x y z)) = (K (b (b x u) w) (L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9144 x y z u w)) (e9121 x y z (b (b x (b (L x y z) u)) w))))
theorem e9146 [Identities X] (x y z u w : X) : (K (b (b (L x y z) u) w) (L x y z)) = (K (b (b x u) w) (L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9145 x y z u w)) (e9132 x (b (L x y z) u) w y z)))
theorem e9147 [Identities X] (x y z : X) : (K (b (b x y) z) x) = (K (x*(b y z)) x) :=
  (Eq.trans (e8968 x y z) (e3130 y z x))
theorem e9148 [Identities X] (x y z u w : X) : (K ((L x y z)*(b u w)) (L x y z)) = (K (b (b x u) w) (L x y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9146 x y z u w)) (e9147 (L x y z) u w)))
theorem e9149 [Identities X] (x y z u w : X) : (s (L (x*(K (b y (x*z)) x)) u w) (L x u w)) = (K (b (b x y) z) (L x u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (L (x*j) u w) (L x u w))) (e8239 x y z))) (e3133 x (b (b x y) z) u w))
theorem e9150 [Identities X] (x y z u w : X) : (K (b (b x y) z) (L x u w)) = (K (b y (x*z)) (L x u w)) :=
  (Eq.trans (Eq.symm (e9149 x y z u w)) (e3133 x (b y (x*z)) u w))
theorem e9151 [Identities X] (x y z u w : X) : (K ((L x y z)*(b u w)) (L x y z)) = (K (b u (x*w)) (L x y z)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9148 x y z u w))) (e9150 x u w y z))
theorem e9152 [Identities X] (x y z u w : X) : (K ((b x y)*(L z u w)) (L z u w)) = (K (b x (z*y)) (L z u w)) :=
  (Eq.trans (e5463 (b x y) (L z u w)) (e9151 z u w x y))
theorem e9153 [Identities X] (x y z u w : X) : (K (b x (y*z)) (L y u w)) = (K ((b x z)*y) (L y u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9141 (b x z) y u w)) (e9152 x z y u w)))
theorem e9154 [Identities X] (x y z u w : X) : (K (b (b x y) z) (L x u w)) = (K ((b y z)*x) (L x u w)) :=
  (Eq.trans (e9150 x y z u w) (e9153 y x z u w))
theorem e9155 [Identities X] (x y z u : X) : (K (b (b x (b y z)) u) (b (y*(s (b y z) x)) z)) = (K ((b (b y z) u)*x) (L x u y)) :=
  (Eq.trans (Eq.symm (e9105 x y z u)) (e9154 x (b y z) u u y))
theorem e9156 [Identities X] (x y z u : X) : (K (b x (y*(z*u))) z) = (K (z*(b x (y*u))) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e3722 x y u z)) (e3735 x y u z)))
theorem e9157 [Identities X] (x y z u : X) : (K (b (b x y) (z*u)) (L z u x)) = (K (b y (x*(z*u))) z) :=
  (Eq.trans (Eq.symm (e2771 (b (b x y) (z*u)) z u x)) (e3136 x y (z*u) z))
theorem e9158 [Identities X] (x y z u : X) : (K ((b (b x y) z)*u) (L u z x)) = (K (b y (x*(u*z))) u) :=
  (Eq.trans (Eq.symm (e9153 (b x y) u z z x)) (e9157 x y u z))
theorem e9159 [Identities X] (x y z u : X) : (K ((b (b x y) z)*u) (L u z x)) = (K (u*(b y (x*z))) u) :=
  (Eq.trans (e9158 x y z u) (e9156 y x u z))
theorem e9160 [Identities X] (x y z u : X) : (K (b (b x (b y z)) u) (b (y*(s (b y z) x)) z)) = (K (x*(b z (y*u))) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e9155 x y z u))) (e9159 y z u x))
theorem e9161 [Identities X] (x y z u : X) : (K x (b (y*(s (b y z) u)) z)) = (L (K x u) (b y z) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b (y*(s (b y z) u)) j))) (e3 y z))) (e2488 x y (b y z) u))
theorem e9162 [Identities X] (x y z u : X) : (K x (b (y*(s (b y z) u)) z)) = (K x (L u (b y z) y)) :=
  (Eq.trans (e9161 x y z u) (e3793 x u (b y z) y))
theorem e9163 [Identities X] (x y z u : X) : (K (b (b x (b y z)) u) (L x (b y z) y)) = (K (x*(b z (y*u))) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e9160 x y z u)) (e9162 (b (b x (b y z)) u) y z x)))
theorem e9164 [Identities X] (x y z u : X) : (K ((b (b x y) z)*u) (L u (b x y) x)) = (K (u*(b y (x*z))) u) :=
  (Eq.symm (Eq.trans (Eq.symm (e9163 u x y z)) (e9154 u (b x y) z (b x y) x)))
theorem e9165 [Identities X] (x y z : X) : (K x (b (s y x) (b z y))) = (K x (T (b z x) y)) :=
  (Eq.trans (e2907 x y (b z y)) (e3174 x y z))
theorem e9166 [Identities X] (x y z : X) : (K (b x y) (T (b z (b x y)) y)) = (K (b x y) (b x (b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x y) (b j (b z y)))) (e165 y x))) (e9165 (b x y) y z)))
theorem e9167 [Identities X] (x y z : X) : (K (s x y) (b z (b y x))) = (K (b y x) (b y (b z x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e9166 y x z)) (e2882 y x (b z (b y x)))))
theorem e9168 [Identities X] (x y z : X) : (K (s x y) (b z (s x y))) = (K (s x y) (b z (b y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (s x y) (b z j))) (e43 x y))) (e7179 (s x y) z y)))
theorem e9169 [Identities X] (x y z : X) : (K (s x y) (s x z)) = (K (b y x) (b z x)) :=
  (Eq.trans (Eq.symm (e3342 (s x y) z x)) (e2519 x y (b z x)))
theorem e9170 [Identities X] (x y z : X) : (R (K x (b y x)) x z) = (K x (b (s (y*z) (x*z)) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (K x (b j x)) x z)) (e15 y z))) (e3160 x (y*z) z))
theorem e9171 [Identities X] (x y z : X) : (R (K (s x y) (b z (s x y))) (s x y) y) = (K (s x y) (b (s (z*y) x) (1:X))) :=
  (Eq.trans (e9170 (s x y) z y) (congrArg (fun j : X => (K (s x y) (b (s (z*y) j) (1:X)))) (e17 x y)))
theorem e9172 [Identities X] (x y z u : X) : (R (K (s x y) z) (s x y) u) = (K (b (s y x) (1:X)) z) :=
  (Eq.trans (e3170 (s x y) z u) (Eq.symm (e2940 y x z)))
theorem e9173 [Identities X] (x y z : X) : (K (b (s x y) (1:X)) (b z (s y x))) = (K (s y x) (b (s (z*x) y) (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (e9171 y x z)) (e9172 y x (b z (s y x)) x)))
theorem e9174 [Identities X] (x y z : X) : (K (b (s x y) (1:X)) (b z (s y x))) = (K (s y x) (s y (z*x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e9173 x y z))) (e2834 (s y x) (z*x) y))
theorem e9175 [Identities X] (x y z : X) : (K (s x y) (s x (z*y))) = (K (s x y) (b z (s x y))) :=
  (Eq.trans (Eq.symm (e9174 y x z)) (e2940 y x (b z (s x y))))
theorem e9176 [Identities X] (x y z : X) : (K (s x y) (b z (s x y))) = (K (b y x) (b (z*y) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9169 x y (z*y))) (e9175 x y z)))
theorem e9177 [Identities X] (x y z : X) : (K (s x y) (b z (b y x))) = (K (b y x) (b (z*y) x)) :=
  (Eq.trans (Eq.symm (e9168 x y z)) (e9176 x y z))
theorem e9178 [Identities X] (x y z : X) : (K (b x y) (b (z*x) y)) = (K (b x y) (b x (b z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e9167 y x z)) (e9177 y x z)))
theorem e9179 [Identities X] (x y z : X) : (K (b (s (b x y) z) y) (b (x*(s (b x y) z)) y)) = (K (b (s (b x y) z) y) z) :=
  (Eq.trans (e9178 (s (b x y) z) y x) (congrArg (fun j : X => (K (b (s (b x y) z) y) j)) (e97 (b x y) z)))
theorem e9180 [Identities X] (x y z : X) : (K (b (s (b x y) z) y) (L z (b x y) x)) = (K (b (s (b x y) z) y) z) :=
  (Eq.trans (Eq.symm (e9162 (b (s (b x y) z) y) x y z)) (e9179 x y z))
theorem e9181 [Identities X] (x y z u w : X) : (K (b x ((b y z)*y)) (L y u w)) = (b (L (T y (b x z)) u w) (L y u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L j u w) (L y u w))) (e3470 y x z))) (e6385 y (b x ((b y z)*y)) u w)))
theorem e9182 [Identities X] (x y z u w : X) : (K (b x ((b y z)*y)) (L y u w)) = (K (b x z) (L y u w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9181 x y z u w))) (e6385 y (b x z) u w))
theorem e9183 [Identities X] (x y z u w : X) : (K (b x (y*z)) (L z u w)) = (K (b x (z*y)) (L z u w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b x (j*z)) (L z u w))) (e9 z y))) (e9182 x z (z*y) u w))
theorem e9184 [Identities X] (x y z u w : X) : (K (b x (y*z)) (L z u w)) = (K ((b x y)*z) (L z u w)) :=
  (Eq.trans (e9183 x y z u w) (e9153 x z y u w))
theorem e9185 [Identities X] (x y z u w : X) : (K (b (s x y) z) (L y u w)) = (K ((b x z)*y) (L y u w)) :=
  (Eq.trans (e9139 x y z u w) (e9184 x z y u w))
theorem e9186 [Identities X] (x y z : X) : (K ((b (b x y) y)*z) (L z (b x y) x)) = (K (b (s (b x y) z) y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e9180 x y z)) (e9185 (b x y) z y (b x y) x)))
theorem e9187 [Identities X] (x y z : X) : (K (b (s (b x y) z) y) z) = (K (z*(b y (x*y))) z) :=
  (Eq.symm (Eq.trans (Eq.symm (e9164 x y y z)) (e9186 x y z)))
theorem e9188 [Identities X] (x y z : X) : (K (b (s (b x y) z) y) z) = (K (z*(T x y)) z) :=
  (Eq.trans (e9187 x y z) (congrArg (fun j : X => (K (z*j) z)) (Eq.symm (e13 x y))))
theorem e9189 [Identities X] (x y z : X) : (K (b (s x y) z) y) = (K (y*(b x z)) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (y*(b j z)) y)) (e17 x y))) (e3727 y (s x y) z)))
theorem e9190 [Identities X] (x y z : X) : (K (x*(b (b y z) z)) x) = (K (x*(T y z)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (e9188 y z x)) (e9189 (b y z) x z)))
theorem e9191 [Identities X] (x y z u : X) : (K x (x*(b (b y z) z))) = (s u ((K (x*(T y z)) x)*u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s u (j*u))) (e9190 x y z))) (e2831 u (x*(b (b y z) z)) x)))
theorem e9192 [Identities X] (x y z : X) : (K x (x*(b (b y z) z))) = (K x (x*(T y z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e9191 x y z (1:X)))) (e2831 (1:X) (x*(T y z)) x))
theorem e9193 [Identities X] (x y z u : X) : (b (T x (x*(K (y*(T z u)) y))) (T ((K y (y*(b (b z u) u)))*x) x)) = (K y (T (y*(b (b z u) u)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x (x*j)) (T ((K y (y*(b (b z u) u)))*x) x))) (e9190 y z u))) (e6634 x (y*(b (b z u) u)) y))
theorem e9194 [Identities X] (x y z u : X) : (b (T x (x*(K (y*(T z u)) y))) (T ((K y (y*(T z u)))*x) x)) = (K y (T (y*(b (b z u) u)) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T x (x*(K (y*(T z u)) y))) (T (j*x) x))) (e9192 y z u))) (e9193 x y z u))
theorem e9195 [Identities X] (x y z u : X) : (K x (T (x*(b (b y z) z)) u)) = (K x (T (x*(T y z)) u)) :=
  (Eq.trans (Eq.symm (e9194 u x y z)) (e6634 u (x*(T y z)) x))
theorem e9196 [Identities X] (x y z : X) : (K x (b (s (b y z) z) x)) = (K x (T (x*(T y z)) z)) :=
  (Eq.trans (Eq.symm (e9089 x (b y z) z)) (e9195 x y z z))
theorem e9197 [Identities X] (x y z u w : X) : (R (K x (T (x*(T y z)) z)) (x*u) w) = (K (R x u w) (b (s (b y z) z) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (x*u) w)) (e9196 x y z))) (e3991 x (b (s (b y z) z) x) u w))
theorem e9198 [Identities X] (x y z u w : X) : (K (R x y z) (b (s (b u w) w) x)) = (K (R x y z) (T (x*(T u w)) w)) :=
  (Eq.trans (Eq.symm (e9197 x u w y z)) (e3991 x (T (x*(T u w)) w) y z))
theorem e9199 [Identities X] (x y z : X) : (K x (b (s y z) x)) = (K x (x*(s z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e8156 x z y)) (e6428 x z y)))
theorem e9200 [Identities X] (x y z u w : X) : (R (K x (x*(s y z))) (x*u) w) = (K (R x u w) (b (s z y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (x*u) w)) (e9199 x z y))) (e3991 x (b (s z y) x) u w))
theorem e9201 [Identities X] (x y z u w : X) : (K (R x y z) (b (s u w) x)) = (K (R x y z) (x*(s w u))) :=
  (Eq.trans (Eq.symm (e9200 x w u y z)) (e3991 x (x*(s w u)) y z))
theorem e9202 [Identities X] (x y z u w : X) : (K (R x y z) (T (x*(T u w)) w)) = (K (R x y z) (x*(s w (b u w)))) :=
  (Eq.trans (Eq.symm (e9198 x y z u w)) (e9201 x y z (b u w) w))
theorem e9203 [Identities X] (x y z u w : X) : (K (R x y z) (T (x*(T u w)) w)) = (K (R x y z) (x*u)) :=
  (Eq.trans (e9202 x y z u w) (congrArg (fun j : X => (K (R x y z) (x*j))) (e165 w u)))
theorem e9204 [Identities X] (x y : X) : (T (b x (1:X)) (x*y)) = (b (b (b x (1:X)) y) y) :=
  (Eq.trans (Eq.symm (e2254 x y)) (e145 (b x (1:X)) y))
theorem e9205 [Identities X] (x y : X) : (T (b x (1:X)) (y*x)) = (b (b (b x (1:X)) y) y) :=
  (Eq.trans (Eq.symm (Eq.symm (e7869 x y))) (e9204 x y))
theorem e9206 [Identities X] (x y : X) : (T (b (b x y) (1:X)) y) = (b (b (b (b x y) (1:X)) x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (b (b x y) (1:X)) j)) (e3 x y))) (e9205 (b x y) x))
theorem e9207 [Identities X] (x y z : X) : (K x (b (T (b (b y z) (1:X)) z) x)) = (K x (b y ((b (b (b y z) (1:X)) y)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (b j x))) (Eq.symm (e9206 y z)))) (e4217 x (b (b (b y z) (1:X)) y) y))
theorem e9208 [Identities X] (x y z : X) : (K x (T (b (b (b y z) (1:X)) x) z)) = (K x (b y ((b (b (b y z) (1:X)) y)*x))) :=
  (Eq.trans (Eq.symm (e7190 x (b (b y z) (1:X)) z)) (e9207 x y z))
theorem e9209 [Identities X] (x y z : X) : (K x (T (b (1:X) ((b y z)*x)) z)) = (K x (b y ((b (b (b y z) (1:X)) y)*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e9208 x y z)) (e4228 x (b y z) (1:X) z)))
theorem e9210 [Identities X] (x y z : X) : (K x (T ((b y z)*x) z)) = (K x (b y ((b (b (b y z) (1:X)) y)*x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j z))) (e10 ((b y z)*x)))) (e9209 x y z))
theorem e9211 [Identities X] (x y z : X) : (K x (T (b (b (b y z) (1:X)) x) y)) = (K x (T ((b y z)*x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e9210 x y z))) (e3174 x y (b (b y z) (1:X)))))
theorem e9212 [Identities X] (x y z : X) : (K x (T (b (1:X) ((b y z)*x)) y)) = (K x (T ((b y z)*x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9211 x y z)) (e4228 x (b y z) (1:X) y)))
theorem e9213 [Identities X] (x y z : X) : (K x (T ((b y z)*x) z)) = (K x (T ((b y z)*x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T j y))) (e10 ((b y z)*x)))) (e9212 x y z)))
theorem e9214 [Identities X] (x y z : X) : (K x (T ((b y z)*x) y)) = (K x (b (s y z) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9086 x y z)) (e9213 x y z)))
theorem e9215 [Identities X] (x y z : X) : (K x (b (s y (y*z)) x)) = (K x (T (z*x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (j*x) y))) (e9 y z))) (e9214 x y (y*z))))
theorem e9216 [Identities X] (x y z u : X) : (K (T x y) (b z (T (T x u) y))) = (K (T x y) (b z (T x y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (T x y) (b z j))) (e63 x y u))) (e7179 (T x y) z u))
theorem e9217 [Identities X] (x y z u : X) : (K x (T (b y (T (T x z) u)) u)) = (K (T x u) (b y (T x u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e9216 x u y z)) (e2562 x u (b y (T (T x z) u)))))
theorem e9218 [Identities X] (x y z u w : X) : (K x (T (b (s y (y*z)) (T (T x u) w)) w)) = (K (T x w) (T (z*(T x w)) y)) :=
  (Eq.trans (e9217 x (s y (y*z)) u w) (e9215 (T x w) y z))
theorem e9219 [Identities X] (x y z : X) : ((K x (T y z))*(T x z)) = (T (T x y) z) :=
  (Eq.trans (Eq.symm (Eq.symm (e2564 x y z))) (e63 x z y))
theorem e9220 [Identities X] (x y z u w : X) : (K x (T (b y ((K x z)*u)) w)) = (T (K x (b y u)) w) :=
  (Eq.trans (e2558 x (b y ((K x z)*u)) w) (congrArg (fun j : X => (T j w)) (e2895 x y z u)))
theorem e9221 [Identities X] (x y z u w : X) : (K x (T (b y ((K x z)*u)) w)) = (K x (T (b y u) w)) :=
  (Eq.symm (Eq.trans (e2558 x (b y u) w) (Eq.symm (e9220 x y z u w))))
theorem e9222 [Identities X] (x y z u w : X) : (K x (T (b y (T (T x z) u)) w)) = (K x (T (b y (T x u)) w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b y j) w))) (e9219 x z u))) (e9221 x y (T z u) (T x u) w))
theorem e9223 [Identities X] (x y z u : X) : (K x (T (b y (T x z)) u)) = (K x (T (b y x) u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (T (b y j) u))) (Eq.symm (e2563 x z)))) (e9221 x y z x u))
theorem e9224 [Identities X] (x y z u w : X) : (K x (T (b y (T (T x z) u)) w)) = (K x (T (b y x) w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e9222 x y z u w))) (e9223 x y u w))
theorem e9225 [Identities X] (x y z u : X) : (K (T x y) (T (z*(T x y)) u)) = (K x (T (b (s u (u*z)) x) y)) :=
  (Eq.trans (Eq.symm (e9218 x u z (1:X) y)) (e9224 x (s u (u*z)) (1:X) y y))
theorem e9226 [Identities X] (x y z u : X) : (K x (T (T (y*(T x z)) u) z)) = (K x (T (b (s u (u*y)) x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e9225 x z y u)) (e2562 x z (T (y*(T x z)) u))))
theorem e9227 [Identities X] (x y z : X) : (K ((T x y)*z) x) = (K (z*(T x y)) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e6 (T x y) z))) (e5684 ((T x y)*z) z x y)))
theorem e9228 [Identities X] (x y z : X) : (b (T (x*(K y x)) z) (T x z)) = (K (T x z) y) :=
  (Eq.symm (Eq.trans (e2385 (T x z) y) (congrArg (fun j : X => (b j (T x z))) (Eq.symm (e7181 x y z)))))
theorem e9229 [Identities X] (x y z u : X) : (b (T (T (x*(K y x)) z) u) (T (T x z) u)) = (K (T (T x z) u) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (T j u) (T (T x z) u))) (e3583 x z y))) (e9228 (T x z) y u))

end AimBound.Cert
