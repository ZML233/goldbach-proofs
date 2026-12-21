import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq020

/-
Equational deductions for the weak AIM theorem.
R. Veroff, AIM Project, https://www.cs.unm.edu/~veroff/AIM_REDONE/
The first source step is nil3_2K@2:8402. The arguments use substitution, equality transitivity
and the elementary loop identities in the supporting modules.
-/
namespace AimBound.Cert
variable {X : Type} [Mul X] [One X] [Laws X]

theorem e12145 [Identities X] (x y z : X) : (T x (s (K y (s z y)) (b z y))) = (T x (s (1:X) (s y z))) :=
  (Eq.trans (e12144 x y z) (e12142 x z y))
theorem e12146 [Identities X] (x y : X) : (T (s (s x (s (1:X) (b x y))) x) (s (1:X) (s y x))) = (b (b (s (s x (s (1:X) (b x y))) x) (1:X)) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (e12123 x y)) (e12145 (s (s x (s (1:X) (b x y))) x) y x)))
theorem e12147 [Identities X] (x y : X) : (T (s (s x (s (1:X) (b x y))) x) (s (1:X) (s y x))) = (b (s (1:X) (s (s x (b (b x y) (1:X))) x)) (1:X)) :=
  (Eq.trans (e12146 x y) (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e12098 x (b x y)))))
theorem e12148 [Identities X] (x y : X) : (T (s (s x (s (1:X) (b x y))) x) (s (1:X) (s y x))) = (s (s x (b (b x y) (1:X))) x) :=
  (Eq.trans (Eq.symm (Eq.symm (e12147 x y))) (e97 (1:X) (s (s x (b (b x y) (1:X))) x)))
theorem e12149 [Identities X] (x y : X) : (s (s x (b (b x y) (1:X))) x) = (b x (s x (b (s y x) (1:X)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12095 x y)) (e12148 x y)))
theorem e12150 [Identities X] (x y : X) : (x*(s (s x (b (b x y) (1:X))) x)) = (s x (b (s y x) (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e12149 x y)))) (e3 x (s x (b (s y x) (1:X)))))
theorem e12151 (x y z u : X) : (((s x y)*y)*z) = u → (b x u) = z :=
  fun h1 => (e117 x z u (Eq.trans (Eq.symm (e21 x y z)) h1))
theorem e12152 [Identities X] (x y : X) : (b x (y*(K (s x y) y))) = (b (y*(s x y)) y) :=
  (e12151 x y (b (y*(s x y)) y) (y*(K (s x y) y)) (e4675 (s x y) y))
theorem e12153 [Identities X] (x y : X) : (b (x*(s y x)) x) = (b y (s y (s y x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b y j)) (Eq.symm (e4380 y x)))) (e12152 y x)))
theorem e12154 [Identities X] (x y : X) : (x*(b (y*(s x y)) y)) = (s x (s x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e12153 y x)))) (e3 x (s x (s x y))))
theorem e12155 [Identities X] (x y z u : X) : (R x (b y z) (K (s y z) u)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R x (b y z) j)) (e7806 y z u))) (e8281 x (b y z) (T u z)))
theorem e12156 [Identities X] (x y z : X) : (b x (y*(K (s x y) z))) = ((b x y)*(K (s x y) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (y*(K (s x y) z)))) (e12155 x x y z))) (e3411 x y (K (s x y) z)))
theorem e12157 [Identities X] (x y : X) : ((b x y)*(K (s x y) y)) = (b (y*(s x y)) y) :=
  (Eq.trans (Eq.symm (e12156 x y y)) (e12152 x y))
theorem e12158 [Identities X] (x y z : X) : (b (s (K x y) z) (1:X)) = (z*(K y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e11676 z y x))) (e97 (1:X) (z*(K y x))))
theorem e12159 [Identities X] (x y : X) : ((b x (1:X))*(K y (b x (1:X)))) = (b x (K y (s (1:X) x))) :=
  (Eq.trans (e1315 x y) (congrArg (fun j : X => (b x j)) (Eq.symm (e3178 y x))))
theorem e12160 [Identities X] (x y : X) : (b x (K y (s (1:X) x))) = (s (y*(b x (1:X))) y) :=
  (Eq.symm (Eq.trans (Eq.symm (Eq.symm (e2350 y (b x (1:X))))) (e12159 x y)))
theorem e12161 [Identities X] (x y : X) : ((s (1:X) x)*(K x y)) = (s (K x y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j x)) (Eq.symm (e5624 x y)))) (e2645 (s (1:X) x) x y)))
theorem e12162 [Identities X] (x y z : X) : (s (K (b x y) (T z x)) (b x y)) = ((s (1:X) (b x y))*(K (s y x) z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (1:X) (b x y))*j)) (e4094 x y z))) (e12161 (b x y) (T z x))))
theorem e12163 [Identities X] (x y z : X) : ((s (1:X) (b x y))*(K (s y x) z)) = (s (K (s y x) z) (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (b x y))) (e4094 x y z))) (e12162 x y z)))
theorem e12164 [Identities X] (x y : X) : (s (K (s (1:X) x) y) (b x (1:X))) = (x*(K (s (1:X) x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (s (1:X) x) y))) (e165 (1:X) x))) (e12163 x (1:X) y)))
theorem e12165 [Identities X] (x y : X) : (s (1:X) ((b x (1:X))*(K y (b x (1:X))))) = (s (K (s (1:X) x) y) (b x (1:X))) :=
  (Eq.trans (e3649 (b x (1:X)) y) (congrArg (fun j : X => (s j (b x (1:X)))) (Eq.symm (e1140 x y))))
theorem e12166 [Identities X] (x y : X) : (s (K (s (1:X) x) y) (b x (1:X))) = (s (1:X) (b x (K y (s (1:X) x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e12159 x y))) (e12165 x y)))
theorem e12167 [Identities X] (x y : X) : (s (1:X) (b x (K y (s (1:X) x)))) = (x*(K (s (1:X) x) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e12164 x y)) (e12166 x y)))
theorem e12168 [Identities X] (x y : X) : (s (1:X) (s (x*(b y (1:X))) x)) = (y*(K (s (1:X) y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e12160 y x))) (e12167 y x))
theorem e12169 [Identities X] (x y z : X) : (s (1:X) (s (x*(b (s y z) (1:X))) x)) = ((s y z)*(K (s z y) x)) :=
  (Eq.trans (e12168 x (s y z)) (congrArg (fun j : X => ((s y z)*j)) (e11036 y z x)))
theorem e12170 [Identities X] (x y : X) : (s (1:X) (s (x*(b (s x y) (1:X))) x)) = (s x (x*(s y x))) :=
  (Eq.trans (e12169 x x y) (e11230 x y x))
theorem e12171 [Identities X] (x y : X) : (s (x*(b (s x y) (1:X))) x) = (b (s x (x*(s y x))) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j (1:X))) (e12170 x y))) (e97 (1:X) (s (x*(b (s x y) (1:X))) x))))
theorem e12172 [Identities X] (x y : X) : (s x (x*(b (b (s y x) (1:X)) (1:X)))) = (b (s (x*(b (s x y) (1:X))) x) (1:X)) :=
  (Eq.trans (e9784 x (s y x)) (congrArg (fun j : X => (b j (1:X))) (Eq.symm (e12171 x y))))
theorem e12173 [Identities X] (x y : X) : (b (s (x*(b (s (K y (s x y)) (b x y)) (1:X))) x) (1:X)) = (s x (x*(b (b (s (s x (s (1:X) (b x y))) x) (1:X)) (1:X)))) :=
  (Eq.symm (Eq.trans (e12172 x (s x (s (1:X) (b x y)))) (congrArg (fun j : X => (b (s (x*(b j (1:X))) x) (1:X))) (Eq.symm (e12122 y x)))))
theorem e12174 [Identities X] (x y : X) : (b (s (x*((b x y)*(K (s x y) y))) x) (1:X)) = (s x (x*(b (b (s (s x (s (1:X) (b x y))) x) (1:X)) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*j) x) (1:X))) (e12158 y (s x y) (b x y)))) (e12173 x y))
theorem e12175 [Identities X] (x y : X) : (b (s (x*(b (y*(s x y)) y)) x) (1:X)) = (s x (x*(b (b (s (s x (s (1:X) (b x y))) x) (1:X)) (1:X)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s (x*j) x) (1:X))) (e12157 x y))) (e12174 x y))
theorem e12176 [Identities X] (x y : X) : (s x (x*(b (b (s (s x (s (1:X) (b x y))) x) (1:X)) (1:X)))) = (b (s (s x (s x y)) x) (1:X)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (s j x) (1:X))) (e12154 x y))) (e12175 x y)))
theorem e12177 [Identities X] (x y : X) : (s x (x*(b (s (1:X) (s (s x (b (b x y) (1:X))) x)) (1:X)))) = (b (s (s x (s x y)) x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (x*(b j (1:X))))) (Eq.symm (e12098 x (b x y))))) (e12176 x y))
theorem e12178 [Identities X] (x y : X) : (s x (x*(s (s x (b (b x y) (1:X))) x))) = (b (s (s x (s x y)) x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x (x*j))) (e97 (1:X) (s (s x (b (b x y) (1:X))) x)))) (e12177 x y))
theorem e12179 [Identities X] (x y : X) : (s x (s x (b (s y x) (1:X)))) = (b (s (s x (s x y)) x) (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e12150 x y))) (e12178 x y))
theorem e12180 [Identities X] (x y : X) : (s (1:X) (s x (s x (b (s y x) (1:X))))) = (s (s x (s x y)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (Eq.symm (e12179 x y)))) (e165 (1:X) (s (s x (s x y)) x)))
theorem e12181 [Identities X] (x y z u w v5 : X) : (K x (K y ((s (s z (s z (b (s u z) (1:X)))) w)*v5))) = (K x (K y (s v5 ((s (s z (s z u)) z)*w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (s v5 (j*w))))) (e12180 z u))) (e12020 x y v5 (s z (s z (b (s u z) (1:X)))) w)))
theorem e12182 [Identities X] (x y z u w : X) : (K x (K (s (s y z) u) (L w z y))) = (K x (K w (s (y*(s (1:X) u)) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11968 (s y z) u (L w z y)))) (e12003 x y z (s (1:X) u) w))
theorem e12183 [Identities X] (x y z u w v5 : X) : (K x (K y (s (z*(s (s u w) u)) v5))) = (K x (K y (s (z*(s (1:X) w)) v5))) :=
  (Eq.trans (Eq.symm (e12006 x z v5 w y u)) (e12182 x z v5 w y))
theorem e12184 [Identities X] (x y z u w v5 : X) : (K x (K y (s (z*(s (s u w) u)) v5))) = (K x (K y ((s w z)*v5))) :=
  (Eq.trans (e12183 x y z u w v5) (e12019 x y z w v5))
theorem e12185 [Identities X] (x y z u w v5 : X) : (K x (K y (s z ((s (s u w) u)*v5)))) = (K x (K y ((s w v5)*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12184 x y v5 u w z)) (e12001 x y v5 (s (s u w) u) z)))
theorem e12186 [Identities X] (x y z u w v5 : X) : (K x (K y ((s (s z (s z (b (s u z) (1:X)))) w)*v5))) = (K x (K y ((s (s z u) w)*v5))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12181 x y z u w v5))) (e12185 x y v5 z (s z u) w))
theorem e12187 [Identities X] (x y z u w v5 : X) : (K x (K y ((s (b z u) w)*v5))) = (K x (K y (v5*(s (s u z) w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (v5*(s (s u j) w))))) (e165 u z))) (e12018 x y v5 u (b z u) w)))
theorem e12188 [Identities X] (x y z u w : X) : (K x (K y ((s (b z (1:X)) u)*w))) = (K x (K y (s (u*z) w))) :=
  (Eq.trans (e12187 x y z (1:X) u w) (e12015 x y w z u))
theorem e12189 [Identities X] (x y z u w v5 : X) : (K x (K y ((s (s z (s z (b u (1:X)))) w)*v5))) = (K x (K y (s (w*u) v5))) :=
  (Eq.trans (e12017 x y z (b u (1:X)) w v5) (e12188 x y u w v5))
theorem e12190 [Identities X] (x y z u w v5 : X) : (K x (K y (s (z*(s u w)) v5))) = (K x (K y ((s (s w u) z)*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12186 x y w u z v5)) (e12189 x y w (s u w) z v5)))
theorem e12191 [Identities X] (x y z u w v5 : X) : (K x (K y (s ((s z u)*w) v5))) = (K x (K y ((s (s u z) w)*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12190 x y w z u v5)) (e12002 x y w (s z u) v5)))
theorem e12192 [Identities X] (x y z u w v5 : X) : (K x (K y (s (z*((s (1:X) u)*w)) v5))) = (K x (K y ((s (s u w) z)*v5))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12045 x y z u w v5))) (e12191 x y w u z v5))
theorem e12193 [Identities X] (x y z u w v5 : X) : (K x (K y (s z (u*((s (1:X) w)*v5))))) = (K x (K y ((s (s w v5) u)*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12192 x y u w v5 z)) (e7406 x y (u*((s (1:X) w)*v5)) z)))
theorem e12194 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) w)*((w*(s (1:X) z))*u)))) = (K x (K y (a w (s (1:X) z) u))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e8047 y w (s (1:X) z) u))) (e12193 x y ((w*(s (1:X) z))*u) w z u)))
theorem e12195 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) w)*((w*(s (1:X) z))*u)))) = (a x (s (1:X) z) (K y (K w u))) :=
  (Eq.trans (e12194 x y z u w) (Eq.symm (e11958 x (s (1:X) z) y w u)))
theorem e12196 [Identities X] (x y z u w : X) : ((K x (T y z))*(z*(K u w))) = ((z*(K u w))*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*(K u w)))) (e10960 x y z u w))) (e2595 x y (z*(K u w))))
theorem e12197 [Identities X] (x y z u : X) : ((K x y)*((s (1:X) y)*(K z u))) = (((s (1:X) y)*(K z u))*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*((s (1:X) y)*(K z u)))) (e9750 x y))) (e12196 x y (s (1:X) y) z u))
theorem e12198 [Identities X] (x y z : X) : (L (K x y) (s (1:X) z) z) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (K x y) (s (1:X) z) j)) (e97 (1:X) z))) (e9068 x y (s (1:X) z)))
theorem e12199 [Identities X] (x y z : X) : (s (L (K x y) (s (1:X) z) z) z) = ((K x y)*(s (1:X) z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (e10255 x y (s (1:X) z) z))) (e61 (K x y) z))
theorem e12200 [Identities X] (x y z : X) : ((K x y)*(s (1:X) z)) = (s (K x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j z)) (e12198 x y z))) (e12199 x y z)))
theorem e12201 [Identities X] (x y z : X) : (T (s (K x y) z) (K x y)) = ((s (1:X) z)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K x y))) (e12200 x y z))) (e5271 x y (s (1:X) z)))
theorem e12202 [Identities X] (x y z : X) : (T (s (1:X) (x*(K y z))) (K z y)) = ((s (1:X) x)*(K z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K z y))) (Eq.symm (e11676 x y z)))) (e12201 z y x))
theorem e12203 [Identities X] (x y z : X) : (T (s (1:X) (x*(K y z))) (K z y)) = (s (1:X) ((K y z)*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e3616 x y z))) (e11743 (x*(K y z)) z y)))
theorem e12204 [Identities X] (x y z : X) : (s (1:X) ((K x y)*z)) = ((s (1:X) z)*(K y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (e12202 z x y)) (e12203 z x y)))
theorem e12205 [Identities X] (x y z u w : X) : ((K x y)*((s (1:X) z)*(K u w))) = (s (K x y) ((K w u)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e12204 w u z))) (e12200 x y ((K w u)*z)))
theorem e12206 [Identities X] (x y z u : X) : (((s (1:X) x)*(K y z))*(K u x)) = (s (K u x) ((K z y)*x)) :=
  (Eq.trans (Eq.symm (e12197 u x y z)) (e12205 u x x y z))
theorem e12207 [Identities X] (x y z u w : X) : (K x (T y (s (K z u) w))) = (K x (T y w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e10959 x y w z u)) (e11551 x y w (K z u))))
theorem e12208 [Identities X] (x y z u w : X) : ((K x (T y z))*(s (K u w) z)) = ((s (K u w) z)*(K x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(s (K u w) z))) (e12207 x y u w z))) (e2595 x y (s (K u w) z)))
theorem e12209 [Identities X] (x y z u : X) : ((K x y)*(s (K z u) u)) = (s (K x y) (T u z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (Eq.symm (e3464 z u)))) (e12200 x y (T u z)))
theorem e12210 [Identities X] (x y z u : X) : (s (K x (T y z)) (T z u)) = ((s (K u z) z)*(K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (e12208 x y z u z)) (e12209 x (T y z) u z)))
theorem e12211 [Identities X] (x y z u : X) : (K x (s (y*(K z x)) u)) = (K x (s y u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s j u))) (e2934 x z y))) (e4519 x (T z y) (y*(K z x)) u)))
theorem e12212 [Identities X] (x y z u w : X) : (K x (K y (s (z*(K u y)) w))) = (K x (K y (s (1:X) (s z w)))) :=
  (Eq.symm (Eq.trans (e4232 x y (s z w)) (congrArg (fun j : X => (K x j)) (Eq.symm (e12211 y z u w)))))
theorem e12213 [Identities X] (x y z u w : X) : (K x (K y (s (z*(K u y)) w))) = (K x (K y (s z w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12212 x y z u w))) (e4232 x y (s z w)))
theorem e12214 [Identities X] (x y z u : X) : (K x (K y (s (K z y) u))) = (K x (K y (s (1:X) u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (s j u)))) (e8 (K z y)))) (e12213 x y (1:X) z u))
theorem e12215 [Identities X] (x y z u : X) : ((s (K x y) z)*(K u (K y (s (1:X) z)))) = (T (s (K x y) z) (K u y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (K x y) z)*j)) (e12214 u y x z))) (e2622 (s (K x y) z) u y))
theorem e12216 [Identities X] (x y z : X) : ((s (K x y) z)*(K x (K y (s (1:X) z)))) = (s (T (K x y) (s (1:X) z)) z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (K x y) z)*j)) (e2589 x y (s (1:X) z)))) (e11861 (K x y) z))
theorem e12217 [Identities X] (x y z : X) : (T (s (K x y) z) (K x y)) = (s (T (K x y) (s (1:X) z)) z) :=
  (Eq.trans (Eq.symm (e12215 x y z x)) (e12216 x y z))
theorem e12218 [Identities X] (x y z : X) : (T (s (K x y) z) (K x y)) = (s (K x (T y (s (1:X) z))) z) :=
  (Eq.trans (e12217 x y z) (congrArg (fun j : X => (s j z)) (Eq.symm (e2558 x y (s (1:X) z)))))
theorem e12219 [Identities X] (x y z : X) : (T (s (K x y) z) (K x y)) = (s (K x (T y z)) z) :=
  (Eq.trans (e12218 x y z) (congrArg (fun j : X => (s j z)) (e11018 x y z)))
theorem e12220 [Identities X] (x y z u : X) : ((T (s (K x y) z) (K x y))*(K u z)) = (s (K x (T y z)) (T z u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u z))) (Eq.symm (e12219 x y z)))) (e5349 (K x (T y z)) z u))
theorem e12221 [Identities X] (x y z u : X) : (((s (1:X) x)*(K y z))*(K u x)) = (s (K y (T z x)) (T x u)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K u x))) (e12201 y z x))) (e12220 y z x u))
theorem e12222 [Identities X] (x y z u : X) : (((s (1:X) x)*(K y z))*(K u x)) = ((s (K u x) x)*(K y z)) :=
  (Eq.trans (e12221 x y z u) (e12210 y z x u))
theorem e12223 [Identities X] (x y z u : X) : (s (K x y) ((K z u)*y)) = ((s (K x y) y)*(K u z)) :=
  (Eq.trans (Eq.symm (e12206 y u z x)) (e12222 y u z x))
theorem e12224 [Identities X] (x y z u : X) : (s (1:X) (K x (L y z u))) = (K (R y z u) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e10250 x y z u))) (e2533 x (R y z u)))
theorem e12225 [Identities X] (x y z u : X) : (K (R x y z) u) = (K (L x y z) u) :=
  (Eq.trans (Eq.symm (e12224 u x y z)) (e2533 u (L x y z)))
theorem e12226 [Identities X] (x y z u : X) : (s (((K x y)*z)*u) ((K x y)*u)) = (T (R z (K x y) u) (K x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (K x y))) (Eq.symm (e135 z (K x y) u)))) (e6146 (s (((K x y)*z)*u) ((K x y)*u)) x y)))
theorem e12227 [Identities X] (x y z u w v5 v6 : X) : (K x (K (T (R y (K z u) w) (K z u)) (L v5 ((K z u)*w) v6))) = (K x (K v5 (s ((((K z u)*y)*w)*v6) (v6*((K z u)*w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K j (L v5 ((K z u)*w) v6)))) (e12226 z u y w))) (e11982 x (((K z u)*y)*w) ((K z u)*w) v5 v6))
theorem e12228 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (s ((((K z u)*w)*v5)*v6) (v6*((K z u)*v5))))) = (K x (K (R w (K z u) v5) (L y ((K z u)*v5) v6))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11190 (R w (K z u) v5) z u (L y ((K z u)*v5) v6)))) (e12227 x w z u v5 y v6)))
theorem e12229 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (s ((((K z u)*w)*v5)*v6) (v6*((K z u)*v5))))) = (K x (K (L w (K z u) v5) (L y ((K z u)*v5) v6))) :=
  (Eq.trans (e12228 x y z u w v5 v6) (congrArg (fun j : X => (K x j)) (e12225 w (K z u) v5 (L y ((K z u)*v5) v6))))
theorem e12230 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (s ((((K z u)*w)*v5)*v6) (v6*((K z u)*v5))))) = (K x (K w (L (L y ((K z u)*v5) v6) (K z u) v5))) :=
  (Eq.trans (e12229 x y z u w v5 v6) (congrArg (fun j : X => (K x j)) (e7216 w (K z u) v5 (L y ((K z u)*v5) v6))))
theorem e12231 [Identities X] (x y z u w : X) : (K x (K (s (K y z) u) w)) = (K x (K u w)) :=
  (Eq.symm (Eq.trans (Eq.symm (e11810 x w y z u)) (e3184 x w (s (K y z) u))))
theorem e12232 [Identities X] (x y z u w v5 v6 : X) : (K x (K (s (K y z) u) w)) = (K x (K (u*(K v5 v6)) w)) :=
  (Eq.trans (e12231 x y z u w) (Eq.symm (e11812 x u v5 v6 w)))
theorem e12233 [Identities X] (x y z u w v5 v6 v7 : X) : (K x (K (y*(K z u)) (L w (K v5 v6) v7))) = (K x (K w (L (s (K v5 v6) y) y v7))) :=
  (Eq.trans (Eq.symm (e12232 x v5 v6 y (L w (K v5 v6) v7) z u)) (e10825 x (K v5 v6) y w v7))
theorem e12234 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (L (s (K z u) w) v5 v6))) = (K x (K w (L y v5 v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e7216 y v5 v6 (s (K z u) w)))) (e11810 x (L y v5 v6) z u w))
theorem e12235 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (L (s (K z u) w) v5 v6))) = (K x (K y (L w v5 v6))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12234 x y z u w v5 v6))) (e4876 x w y v5 v6))
theorem e12236 [Identities X] (x y z u w v5 v6 v7 : X) : (K x (K (y*(K z u)) (L w (K v5 v6) v7))) = (K x (K w (L y y v7))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12233 x y z u w v5 v6 v7))) (e12235 x w v5 v6 y y v7))
theorem e12237 [Identities X] (x y z u w v5 v6 v7 : X) : (K x (K (y*(K z u)) (L w (K v5 v6) v7))) = (K x (K y w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e12236 x y z u w v5 v6 v7))) (e11950 x w y v7))
theorem e12238 [Identities X] (x y z u w v5 : X) : (K x (K y (L z (K u w) v5))) = (K x (K y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e5192 y (L z (K u w) v5)))) (e12237 x y (L z (K u w) v5) y z u w v5))
theorem e12239 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (s ((((K z u)*w)*v5)*v6) (v6*((K z u)*v5))))) = (K x (K w (L y ((K z u)*v5) v6))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12230 x y z u w v5 v6))) (e12238 x w (L y ((K z u)*v5) v6) z u v5))
theorem e12240 [Identities X] (x y z u w v5 v6 v7 : X) : (K x (K y (s z ((L (K u w) v5 v6)*v7)))) = (K x (K y (s v7 z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (s z (j*v7))))) (e2964 u w v5 v6))) (e11546 x y z u (b (L (s (1:X) w) v5 v6) (1:X)) v7))
theorem e12241 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (s z (((K u w)*v5)*v6)))) = (K x (K y (s (v5*v6) z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (s z j)))) (e12030 u w v5 v6))) (e12240 x y z u w v5 v6 (v5*v6)))
theorem e12242 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (s z (((K u w)*v5)*v6)))) = (K x (K y (s z (v5*v6)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12241 x y z u w v5 v6))) (e7406 x y (v5*v6) z))
theorem e12243 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (s z (u*((K w v5)*v6))))) = (K x (K y (s z (v6*u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12242 x y z w v5 v6 u)) (e12000 x y z ((K w v5)*v6) u)))
theorem e12244 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (s z (u*((K w v5)*v6))))) = (K x (K y (s z (u*v6)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12243 x y z u w v5 v6))) (e12000 x y z v6 u))
theorem e12245 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (s ((((K z u)*w)*v5)*v6) (v6*v5)))) = (K x (K w (L y ((K z u)*v5) v6))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12239 x y z u w v5 v6)) (e12244 x y ((((K z u)*w)*v5)*v6) v6 z u v5)))
theorem e12246 [Identities X] (x y z u w : X) : (K x (K y (s ((z*u)*w) (w*u)))) = (K x (K y (L z u w))) :=
  (Eq.trans (Eq.symm (e12002 x y w (z*u) (w*u))) (e11122 x y w z u))
theorem e12247 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (L ((K z u)*w) v5 v6))) = (K x (K w (L y ((K z u)*v5) v6))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12245 x y z u w v5 v6)) (e12246 x y ((K z u)*w) v5 v6)))
theorem e12248 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (L (z*(K u w)) v5 v6))) = (K x (K z (L y v5 v6))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11812 x z u w (L y v5 v6))) (e4876 x (z*(K u w)) y v5 v6)))
theorem e12249 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (L ((K z u)*w) v5 v6))) = (K x (K w (L y v5 v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (L j v5 v6)))) (e2557 w z u))) (e12248 x y w z (T u w) v5 v6))
theorem e12250 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (L z ((K u w)*v5) v6))) = (K x (K y (L z v5 v6))) :=
  (Eq.trans (Eq.symm (e12247 x z u w y v5 v6)) (e12249 x z u w y v5 v6))
theorem e12251 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (L z (s (K u w) v5) v6))) = (K x (K y (L z (s (1:X) v5) v6))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (L z j v6)))) (e12200 u w v5))) (e12250 x y z u w (s (1:X) v5) v6))
theorem e12252 [Identities X] (x y z u w v5 : X) : (K x (K y (((s z u)*w)*(T v5 (w*((s (1:X) u)*z)))))) = (K x (K y (v5*(w*((s (1:X) u)*z))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e23 (w*((s (1:X) u)*z)) v5))) (e12043 x y w u z (T v5 (w*((s (1:X) u)*z))))))
theorem e12253 [Identities X] (x y z u w : X) : (K x (K y (z*(T u w)))) = (K x (K y (u*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (j*z)))) (e2799 u w))) (e12013 x y (T u w) w u z)))
theorem e12254 [Identities X] (x y z u w v5 : X) : (K x (K y (z*(u*((s (1:X) w)*v5))))) = (K x (K y (z*((s v5 w)*u)))) :=
  (Eq.trans (Eq.symm (e12252 x y v5 w u z)) (e12253 x y ((s v5 w)*u) z (u*((s (1:X) w)*v5))))
theorem e12255 [Identities X] (x y z u : X) : (K x (K (b y z) u)) = (K x (K u (s z y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e4416 z y u))) (e10821 x (s z y) u z))
theorem e12256 [Identities X] (x y z u : X) : (K x (K y (s z u))) = (K x (K y (b z u))) :=
  (Eq.trans (Eq.symm (e12255 x u z y)) (e7892 x u z y))
theorem e12257 [Identities X] (x y z u w : X) : (K x (K y (s (z*u) (z*(u*w))))) = (K x (K y (L w u z))) :=
  (Eq.trans (e12256 x y (z*u) (z*(u*w))) (congrArg (fun j : X => (K x (K y j))) (Eq.symm (e30 w u z))))
theorem e12258 [Identities X] (x y z u w : X) : (K x (K y ((s z u)*(u*((s (1:X) z)*w))))) = (K x (K y (L w (s (1:X) z) u))) :=
  (Eq.trans (Eq.symm (e12019 x y u z (u*((s (1:X) z)*w)))) (e12257 x y u (s (1:X) z) w))
theorem e12259 [Identities X] (x y z u w : X) : (K x (K y ((s z u)*((s w z)*u)))) = (K x (K y (L w (s (1:X) z) u))) :=
  (Eq.trans (Eq.symm (e12254 x y (s z u) u z w)) (e12258 x y z u w))
theorem e12260 [Identities X] (x y z u w : X) : (K x (K y (z*(u*w)))) = (K x (K y (z*(w*u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e2794 z w u))) (e11538 x y (z*(w*u)) (L w u z) u))
theorem e12261 [Identities X] (x y z u w : X) : (K x (K y (z*(u*(s (1:X) w))))) = (K x (K y ((s u w)*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12025 x y z w u)) (e12260 x y z (s (1:X) w) u)))
theorem e12262 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) w)*(s u (s (1:X) w))))) = (K x (K y (L z (s (1:X) u) (s (1:X) w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12259 x y u (s (1:X) w) z)) (e12261 x y (s u (s (1:X) w)) (s z u) w)))
theorem e12263 [Identities X] (x y z u w v5 : X) : (K x (K y (z*(u*(K w v5))))) = (K x (K y (z*u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (z*j)))) (e2595 w v5 u))) (e11541 x y z w (T v5 u) u))
theorem e12264 [Identities X] (x y z u w v5 : X) : (K x (K y (z*(u*(w*(s v5 w)))))) = (K x (K y (z*(u*v5)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (z*j)))) (e4199 u v5 w))) (e12263 x y z (u*v5) w (b u (b w (u*v5)))))
theorem e12265 [Identities X] (x y z u w v5 : X) : (K x (K y (z*((s (s u (s (1:X) w)) w)*v5)))) = (K x (K y (z*(v5*u)))) :=
  (Eq.trans (Eq.symm (e12254 x y z v5 w (s u (s (1:X) w)))) (e12264 x y z v5 (s (1:X) w) u))
theorem e12266 [Identities X] (x y z u w v5 : X) : (K x (K y (z*((T u w)*v5)))) = (K x (K y ((u*v5)*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12033 x y u w v5 z)) (e10846 x y ((T u w)*v5) z)))
theorem e12267 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (z*((s (s u (s (1:X) w)) w)*(T v5 v6))))) = (K x (K y ((v5*u)*z))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12265 x y z u w (T v5 v6)))) (e12266 x y z v5 v6 u))
theorem e12268 [Identities X] (x y z u w v5 : X) : (K x (K y (z*((s u (s (1:X) w))*(K w v5))))) = (K x (K y ((w*u)*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (z*j)))) (e2443 (s u (s (1:X) w)) w v5))) (e12267 x y z u w w v5))
theorem e12269 [Identities X] (x y z u w : X) : (K x (K y (z*(s u (s (1:X) w))))) = (K x (K y ((w*u)*z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11700 y z (s u (s (1:X) w)) w))) (e12268 x y z u w (s (1:X) w)))
theorem e12270 [Identities X] (x y z u w : X) : (K x (K y ((z*u)*(s (s w u) z)))) = (K x (K y (L w (s (1:X) u) (s (1:X) z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12262 x y w u z)) (e12269 x y (s (s w u) z) u z)))
theorem e12271 [Identities X] (x y z u w v5 : X) : (K x (K y (s (z*(T u w)) v5))) = (K x (K y (s (z*u) v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (s j v5)))) (e6407 z u w))) (e11545 x y (b (s z (z*u)) (1:X)) w (z*u) v5))
theorem e12272 [Identities X] (x y z u w v5 : X) : (K x (K y (s z ((T u w)*v5)))) = (K x (K y (s (v5*u) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12271 x y v5 u w z)) (e12001 x y v5 (T u w) z)))
theorem e12273 [Identities X] (x y z u w v5 : X) : (K x (K y (s (z*(s u w)) v5))) = (K x (K y (s v5 ((b w u)*z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (s v5 (j*z))))) (e43 u w))) (e12272 x y v5 (s u w) w z)))
theorem e12274 [Identities X] (x y z u w v5 : X) : (K x (K y (s z ((b u w)*v5)))) = (K x (K y ((s (s u w) v5)*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12190 x y v5 w u z)) (e12273 x y v5 w u z)))
theorem e12275 [Identities X] (x y z u w v5 : X) : (K x (K y ((s (s z u) (T w (b z u)))*v5))) = (K x (K y (s v5 (w*(b z u))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (s v5 j)))) (e23 (b z u) w))) (e12274 x y v5 z u (T w (b z u)))))
theorem e12276 [Identities X] (x y z u w v5 : X) : (K x (K y (s z (u*(b w v5))))) = (K x (K y (z*(s (s w v5) u)))) :=
  (Eq.trans (Eq.symm (e12275 x y w v5 u z)) (e12014 x y (s w v5) u (b w v5) z))
theorem e12277 [Identities X] (x y z u w v5 : X) : (K x (K y (s z (u*(s w v5))))) = (K x (K y (s z (u*(b v5 w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (s z (u*j))))) (e8110 v5 w))) (e12244 x y z u v5 (s w v5) (b v5 w)))
theorem e12278 [Identities X] (x y z u w v5 : X) : (K x (K y (s z (u*(s w v5))))) = (K x (K y (z*(s (s v5 w) u)))) :=
  (Eq.trans (e12277 x y z u w v5) (e12276 x y z u v5 w))
theorem e12279 [Identities X] (x y z u w : X) : (K x (K y (T (L z (s u z) w) (s u z)))) = (K x (K y (s (w*u) (w*(s u z))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e11134 y z (s u z) w u)))) (e11121 x y u (s u z) w))
theorem e12280 [Identities X] (x y z u w : X) : (K x (T (L (K y z) u w) (s u z))) = (K x (K y (s (w*u) (w*(s u z))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11137 y z u w (s u z)))) (e12279 x y z u w))
theorem e12281 [Identities X] (x y z u : X) : (K x (s (1:X) (L (s (1:X) y) z u))) = (s (1:X) (L (K y x) z u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (1:X) j)) (e3062 y z u x))) (e2533 (s (1:X) (L (s (1:X) y) z u)) x)))
theorem e12282 [Identities X] (x y z u : X) : (K x (K y (T z u))) = (K x (T (K z y) u)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e2521 z u y))) (e3184 x (T z u) y)))
theorem e12283 [Identities X] (x y z u w v5 : X) : (K x (K y (T (s (1:X) (L (s (1:X) z) u w)) v5))) = (K x (T (L (K z y) u w) v5)) :=
  (Eq.trans (e12282 x y (s (1:X) (L (s (1:X) z) u w)) v5) (congrArg (fun j : X => (K x (T j v5))) (e3062 z u w y)))
theorem e12284 [Identities X] (x y z u w v5 : X) : (K x (T (L (K y z) u w) v5)) = (K x (K z (s (1:X) (L (s (1:X) y) u w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e10830 x z (s (1:X) (L (s (1:X) y) u w)) v5)) (e12283 x z y u w v5)))
theorem e12285 [Identities X] (x y z u w v5 : X) : (K x (T (L (K y z) u w) v5)) = (K x (s (1:X) (L (K y z) u w))) :=
  (Eq.trans (e12284 x y z u w v5) (congrArg (fun j : X => (K x j)) (e12281 z y u w)))
theorem e12286 [Identities X] (x y z u w : X) : (K x (s (1:X) (L (K y z) u w))) = (K x (K y (L z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e3126 y z u w)))) (e4875 x z y u w))
theorem e12287 [Identities X] (x y z u w : X) : (K x (s (1:X) (L (K y z) u w))) = (K x (L (K y z) u w)) :=
  (Eq.trans (e12286 x y z u w) (congrArg (fun j : X => (K x j)) (Eq.symm (e3793 y z u w))))
theorem e12288 [Identities X] (x y z u w v5 : X) : (K x (T (L (K y z) u w) v5)) = (K x (L (K y z) u w)) :=
  (Eq.trans (Eq.symm (Eq.symm (e12285 x y z u w v5))) (e12287 x y z u w))
theorem e12289 [Identities X] (x y z u w v5 : X) : (K x (T (L (K y z) u w) v5)) = (K x (K z (L y u w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12288 x y z u w v5))) (e4875 x y z u w))
theorem e12290 [Identities X] (x y z u w : X) : (K x (K y (s (z*u) (z*(s u w))))) = (K x (K w (L y u z))) :=
  (Eq.trans (Eq.symm (e12280 x y w u z)) (e12289 x y w u z (s u w)))
theorem e12291 [Identities X] (x y z u w : X) : (K x (K y ((z*u)*(s (s w u) z)))) = (K x (K w (L y u z))) :=
  (Eq.trans (Eq.symm (e12278 x y (z*u) z u w)) (e12290 x y z u w))
theorem e12292 [Identities X] (x y z u w : X) : (K x (K y (L z (s (1:X) u) (s (1:X) w)))) = (K x (K z (L y u w))) :=
  (Eq.trans (Eq.symm (e12270 x y w u z)) (e12291 x y w u z))
theorem e12293 [Identities X] (x y z : X) : (K (b x (1:X)) (K y z)) = (K y (K x z)) :=
  (Eq.symm (Eq.trans (Eq.symm (e4759 y z x)) (e2590 y z (b x (1:X)))))
theorem e12294 [Identities X] (x y z u w : X) : ((a x y (K z (K u w)))*(K x (K z w))) = (K z (K w (L x y (b u (1:X))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y j)*(K x (K z w)))) (e12293 u z w))) (e11992 x y (b u (1:X)) z w))
theorem e12295 [Identities X] (x y z u w : X) : ((a x y (K z (K u w)))*(K x (K z w))) = (K z (K w (L x y u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y j)*(K x (K z w)))) (e2620 u z w))) (e11992 x y u z w))
theorem e12296 [Identities X] (x y z u w : X) : (K x (K y (L z u (b w (1:X))))) = (K x (K y (L z u w))) :=
  (Eq.trans (Eq.symm (e12294 z u x w y)) (e12295 z u x w y))
theorem e12297 [Identities X] (x y z u w : X) : (K x (K y (L z u (s (1:X) w)))) = (K x (K y (L z u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (L z u j)))) (e97 (1:X) w))) (e12296 x y z u (s (1:X) w))))
theorem e12298 [Identities X] (x y z u w : X) : (K x (K y (L z (s (1:X) u) w))) = (K x (K z (L y u w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12292 x y z u w)) (e12297 x y z (s (1:X) u) w)))
theorem e12299 [Identities X] (x y z u w v5 v6 : X) : (K x (K y (L z (s (K u w) v5) v6))) = (K x (K z (L y v5 v6))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12251 x y z u w v5 v6))) (e12298 x y z v5 v6))
theorem e12300 [Identities X] (x y z u w v5 : X) : ((K x (L (K y z) (s (K u w) w) v5))*(K (K y z) x)) = (a v5 (s (K u w) ((K z y)*w)) (K (K y z) x)) :=
  (Eq.trans (e3677 x (K y z) (s (K u w) w) v5) (congrArg (fun j : X => (a v5 j (K (K y z) x))) (Eq.symm (e12223 u w z y))))
theorem e12301 [Identities X] (x y z u w v5 : X) : ((K x (K y (L z (s (K u w) w) v5)))*(K (K z y) x)) = (a v5 (s (K u w) ((K y z)*w)) (K (K z y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (K z y) x))) (e4875 x z y (s (K u w) w) v5))) (e12300 x z y u w v5))
theorem e12302 [Identities X] (x y z u w v5 : X) : (a x (s (K y z) ((K u w)*z)) (K (K w u) v5)) = ((K v5 (K w (L u z x)))*(K (K w u) v5)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K (K w u) v5))) (e12299 v5 u w y z z x))) (e12301 v5 u w y z x)))
theorem e12303 [Identities X] (x y z u w v5 : X) : (a x (s (K y z) ((K u w)*z)) (K (K w u) v5)) = ((K v5 (K w (L u z x)))*(K v5 (K w u))) :=
  (Eq.trans (e12302 x y z u w v5) (congrArg (fun j : X => ((K v5 (K w (L u z x)))*j)) (e3652 w u v5)))
theorem e12304 [Identities X] (x y z u : X) : ((K x (K y z))*(K x (K y u))) = (K ((K y z)*(K u y)) x) :=
  (Eq.symm (Eq.trans (e6264 y z u x) (Eq.symm (e6261 x y z u))))
theorem e12305 [Identities X] (x y z u w v5 : X) : (a x (s (K y z) ((K u w)*z)) (K (K w u) v5)) = (K ((K w (L u z x))*(K u w)) v5) :=
  (Eq.trans (Eq.symm (Eq.symm (e12303 x y z u w v5))) (e12304 v5 w (L u z x) u))
theorem e12306 [Identities X] (x y z u w v5 : X) : (a x (s (K y z) ((K u w)*z)) (K (K w u) v5)) = (K (a x (z*u) (K u w)) v5) :=
  (Eq.trans (e12305 x y z u w v5) (congrArg (fun j : X => (K j v5)) (e3677 w u z x)))
theorem e12307 [Identities X] (x y z u w : X) : (a x y (K z (K u w))) = (a u y (K z (K x w))) :=
  (Eq.trans (e11957 x y z u w) (congrArg (fun j : X => (a u y j)) (e2590 x w z)))
theorem e12308 [Identities X] (x y z u w : X) : (K (L (K x y) z u) w) = (K w (K y (L x z u))) :=
  (Eq.trans (Eq.symm (Eq.symm (e6392 x y z u w))) (e2620 y w (L x z u)))
theorem e12309 [Identities X] (x y z u w : X) : ((K x (K y z))*(K x (K z (L y u w)))) = (a w u (K x (K y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y z))*j)) (e12308 y z u w x))) (e7497 x (K y z) u w))
theorem e12310 [Identities X] (x y z u w : X) : ((K x (K y (L z u w)))*(K x (K z y))) = (a w u (K x (K z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12309 x z y u w)) (e2722 x (K z y) (K y (L z u w)))))
theorem e12311 [Identities X] (x y z u w : X) : ((K x (K y (L z u w)))*(K x (K z y))) = (a z u (K x (K w y))) :=
  (Eq.trans (e12310 x y z u w) (e12307 w u x z y))
theorem e12312 [Identities X] (x y z u w : X) : ((K x (K y (L z u w)))*(K x (K y z))) = (a z u (K x (K w y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (K y (L z u w)))*j)) (e3184 x z y))) (e12311 x y z u w))
theorem e12313 [Identities X] (x y z u w : X) : (K ((K x (L y z u))*(K y x)) w) = (a y z (K w (K u x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12312 w x y z u)) (e12304 w x (L y z u) y)))
theorem e12314 [Identities X] (x y z u w : X) : (K (a x (y*z) (K z u)) w) = (a z y (K w (K x u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j w)) (e3677 u z y x))) (e12313 u z y x w))
theorem e12315 [Identities X] (x y z u w : X) : (K (a x (y*z) (K z u)) w) = (a z y (K w (K u x))) :=
  (Eq.trans (e12314 x y z u w) (congrArg (fun j : X => (a z y j)) (e3184 w x u)))
theorem e12316 [Identities X] (x y z u w v5 : X) : (a x (s (K y z) ((K u w)*z)) (K (K w u) v5)) = (a u z (K v5 (K w x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12306 x y z u w v5))) (e12315 x z u w v5))
theorem e12317 [Identities X] (x y z u w v5 : X) : (a x ((s (K y z) z)*(K u w)) (K (K u w) v5)) = (a w z (K v5 (K u x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (K (K u w) v5))) (e12223 y z w u))) (e12316 x y z w u v5))
theorem e12318 [Identities X] (x y z u w v5 : X) : (a x ((s (K y z) z)*(K u w)) (K v5 (K u w))) = (a w z (K v5 (K u x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x ((s (K y z) z)*(K u w)) j)) (e3652 u w v5))) (e12317 x y z u w v5))
theorem e12319 [Identities X] (x y z u w v5 : X) : (a x (s (K y z) z) (K u (K w v5))) = (a v5 z (K u (K w x))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12318 x y z w v5 u)) (e7499 x (s (K y z) z) (K w v5) u)))
theorem e12320 [Identities X] (x y z u w : X) : (a x (s (1:X) y) (K z (K u w))) = (a w y (K z (K u x))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (s j y) (K z (K u w)))) (e7022 (1:X) y))) (e12319 x (b (b ((1:X)*y) (1:X)) (1:X)) y z u w))
theorem e12321 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) w)*((w*(s (1:X) z))*u)))) = (a u z (K y (K w x))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12195 x y z u w))) (e12320 x z y w u))
theorem e12322 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) w)*((w*(s (1:X) z))*u)))) = (a u z (K x (K y w))) :=
  (Eq.trans (e12321 x y z u w) (congrArg (fun j : X => (a u z j)) (e2590 y w x)))
theorem e12323 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) (s (1:X) (s (K w (s (1:X) z)) w)))*(((s (1:X) z)*(s (1:X) (s (1:X) w)))*u)))) = (a u z (K x (K y (s (1:X) (s (K w (s (1:X) z)) w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y ((s (s z u) (s (1:X) (s (K w (s (1:X) z)) w)))*(j*u))))) (e7122 w (s (1:X) z)))) (e12322 x y z u (s (1:X) (s (K w (s (1:X) z)) w))))
theorem e12324 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) (s (1:X) (s (K w (s (1:X) z)) w)))*(((s (1:X) z)*w)*u)))) = (a u z (K x (K y (s (1:X) (s (K w (s (1:X) z)) w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11712 y (s (s z u) (s (1:X) (s (K w (s (1:X) z)) w))) (s (1:X) z) w u))) (e12323 x y z u w))
theorem e12325 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) (w*(K (s (1:X) z) w)))*(((s (1:X) z)*w)*u)))) = (a u z (K x (K y (s (1:X) (s (K w (s (1:X) z)) w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11702 y (s z u) w (s (1:X) z) w (((s (1:X) z)*w)*u)))) (e12324 x y z u w))
theorem e12326 [Identities X] (x y z u w : X) : (K x (K y (((s (s z u) w)*(K w (s (1:X) z)))*(((s (1:X) z)*w)*u)))) = (a u z (K x (K y (s (1:X) (s (K w (s (1:X) z)) w))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (j*(((s (1:X) z)*w)*u))))) (e5197 (s z u) w (s (1:X) z)))) (e12325 x y z u w))
theorem e12327 [Identities X] (x y z u w v5 : X) : (K x (K y (z*(((s (1:X) u)*w)*v5)))) = (K x (K y (z*((s w u)*v5)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12254 x y z v5 u w)) (e12260 x y z v5 ((s (1:X) u)*w))))
theorem e12328 [Identities X] (x y z u w : X) : (K x (K y (((s (s z u) w)*(K w (s (1:X) z)))*((s w z)*u)))) = (a u z (K x (K y (s (1:X) (s (K w (s (1:X) z)) w))))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12326 x y z u w)) (e12327 x y ((s (s z u) w)*(K w (s (1:X) z))) z w u)))
theorem e12329 [Identities X] (x y z u w : X) : (K x (K y (((s z u)*w)*(s (s u w) z)))) = (a w u (K x (K y (s (1:X) (s (K z (s (1:X) u)) z))))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12328 x y u w z)) (e12013 x y (s (s u w) z) z (s (1:X) u) ((s z u)*w))))
theorem e12330 [Identities X] (x y z u w : X) : (K x (K y (((s z u)*w)*(s (s u w) z)))) = (a w u (K x (K y (z*(K (s (1:X) u) z))))) :=
  (Eq.trans (e12329 x y z u w) (congrArg (fun j : X => (a w u (K x j))) (e3665 y z (s (1:X) u) z)))
theorem e12331 [Identities X] (x y z u w : X) : (K x (K y (((s z u)*w)*(s (s u w) z)))) = (a w u (K x (K y z))) :=
  (Eq.trans (e12330 x y z u w) (congrArg (fun j : X => (a w u j)) (e11539 x y z (s (1:X) u) z)))
theorem e12332 [Identities X] (x y z u w : X) : (a x y (K z (K u w))) = (a w y (K z (K x u))) :=
  (Eq.trans (e11955 x y z u w) (congrArg (fun j : X => (a w y j)) (e2620 x z u)))
theorem e12333 [Identities X] (x y z u w : X) : (a x y (K z (K u w))) = (K z (K x (a w y u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e11954 u y z w x)) (e12332 u y z w x)))
theorem e12334 [Identities X] (x y z u w : X) : (K x (K y (s ((b z u)*(w*z)) (T (w*u) (a w z (b z u)))))) = (K x (K y (a w z (b z u)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e4589 w z u))) (e12002 x y (w*z) (b z u) (T (w*u) (a w z (b z u))))))
theorem e12335 [Identities X] (x y z u w : X) : (K x (K y (s ((b z u)*(w*z)) (T (w*u) (a w z (b z u)))))) = (a y z (K x (K (b z u) w))) :=
  (Eq.trans (e12334 x y z u w) (Eq.symm (e12333 y z x (b z u) w)))
theorem e12336 [Identities X] (x y z u w : X) : (K x (K y (s ((b z u)*(w*z)) (T (w*u) (a w z (b z u)))))) = (a y z (K x (K w (s u z)))) :=
  (Eq.trans (e12335 x y z u w) (congrArg (fun j : X => (a y z j)) (e12255 x z u w)))
theorem e12337 [Identities X] (x y z u w : X) : (K x (K y (s z (T u w)))) = (K x (K y (s z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e5349 z u w))) (e11539 x y (s z u) w u))
theorem e12338 [Identities X] (x y z u w : X) : (K x (K y (s ((b z u)*(w*z)) (w*u)))) = (a y z (K x (K w (s u z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12336 x y z u w)) (e12337 x y ((b z u)*(w*z)) (w*u) (a w z (b z u)))))
theorem e12339 [Identities X] (x y z u w v5 : X) : (K x (K y (s ((b z u)*w) v5))) = (K x (K y ((s (s z u) w)*v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12274 x y v5 z u w)) (e7406 x y v5 ((b z u)*w))))
theorem e12340 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) (w*z))*(w*u)))) = (a y z (K x (K w (s u z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12338 x y z u w)) (e12339 x y z u (w*z) (w*u))))
theorem e12341 [Identities X] (x y z u : X) : (K (x*y) (K z u)) = (K z (K u (y*x))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K z j)) (e4754 u x y))) (e10807 z u (x*y) x)))
theorem e12342 [Identities X] (x y z u : X) : (K x (K y (z*u))) = (K y (K x (u*z))) :=
  (Eq.trans (Eq.symm (e12341 u z x y)) (e2585 (u*z) x y))
theorem e12343 [Identities X] (x y z u w : X) : (K x (K y ((z*u)*(s (s w u) (z*w))))) = (a x w (K y (K z (s u w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12340 y x w u z)) (e12342 y x (s (s w u) (z*w)) (z*u))))
theorem e12344 [Identities X] (x y z u w : X) : (K x (K y (((s z u)*w)*(s (s u w) z)))) = (a x u (K y (K (s z u) (s w u)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (((s z u)*w)*(s (s u w) j))))) (e17 z u))) (e12343 x y (s z u) w u))
theorem e12345 [Identities X] (x y z u w : X) : (a x y (K z (K (s u y) (s w y)))) = (a w y (K x (K z u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12331 x z u y w)) (e12344 x z u y w)))
theorem e12346 [Identities X] (x y z u w : X) : (a x (b y z) (K u (K y (s w (b y z))))) = (a w (b y z) (K x (K u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b y z) (K u (K j (s w (b y z)))))) (e165 z y))) (e12345 x (b y z) u z w))
theorem e12347 [Identities X] (x y z u w : X) : (a x (b y z) (K u (K y (w*(s y z))))) = (a w (b y z) (K x (K u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b y z) j)) (e11669 u y w y z))) (e12346 x y z u w))
theorem e12348 [Identities X] (x y z u w : X) : (a x (b y z) (K y (K u (w*(s y z))))) = (a w (b y z) (K x (K u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b y z) j)) (e2620 u y (w*(s y z))))) (e12347 x y z u w))
theorem e12349 [Identities X] (x y z u w : X) : (a x (b y z) (K y (K u (s w z)))) = (a w (b y z) (K x (K u z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b y z) j)) (e10860 y u w z))) (e12348 x y z u w))
theorem e12350 [Identities X] (x y z u w : X) : (a x (b y z) (K u (K w z))) = (a u z (K y (K w (s x z)))) :=
  (Eq.trans (Eq.symm (e12349 u y z w x)) (e11988 u y z w (s x z)))
theorem e12351 [Identities X] (x y z u w : X) : (a x (b y z) (K u (K z w))) = (a u z (K y (K w (s x z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (b y z) j)) (e3184 u w z))) (e12350 x y z u w))
theorem e12352 [Identities X] (x y z u w : X) : (L (K x y) z u) = (w*(K x y)) → (a x z (K u y)) = w :=
  fun h1 => (e18 (a x z (K u y)) (K x y) w (Eq.trans (e11991 x z u y) h1))
theorem e12353 [Identities X] (x y z u w v5 v6 : X) : (L (K x (K y z)) ((K u w)*v5) v6) = (K y (K z (L x v5 v6))) :=
  (Eq.trans (e4872 x y z ((K u w)*v5) v6) (e12250 y z x u w v5 v6))
theorem e12354 [Identities X] (x y z u w v5 v6 : X) : (L (K x (K y z)) ((K u w)*v5) v6) = ((a x v5 (K v6 (K y z)))*(K x (K y z))) :=
  (Eq.symm (Eq.trans (e11992 x v5 v6 y z) (Eq.symm (e12353 x y z u w v5 v6))))
theorem e12355 [Identities X] (x y z u w v5 v6 : X) : (a x ((K y z)*u) (K w (K v5 v6))) = (a x u (K w (K v5 v6))) :=
  (e12352 x (K v5 v6) ((K y z)*u) w (a x u (K w (K v5 v6))) (e12354 x v5 v6 y z u w))
theorem e12356 [Identities X] (x y z u w v5 : X) : (a x (s y z) (K u (K w v5))) = (a x (b z y) (K u (K w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (K u (K w v5)))) (e8110 z y))) (e12355 x z (s y z) (b z y) u w v5))
theorem e12357 [Identities X] (x y z u w : X) : (a x (s y z) (K u (K y w))) = (a u y (K z (K w (s x y)))) :=
  (Eq.trans (e12356 x y z u y w) (e12351 x z y u w))
theorem e12358 [Identities X] (x y z u w v5 : X) : (a x (y*(s z y)) (K u (K w v5))) = (a x z (K u (K w v5))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (a x j (K u (K w v5)))) (e4545 y z))) (e12355 x (b y z) y (y*(s z y)) u w v5)))
theorem e12359 [Identities X] (x y z u w : X) : (a x (y*z) (K u (K w z))) = (a x y (K z (K u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (y*z) j)) (Eq.symm (e2590 u w z)))) (e11717 x y z (K u w)))
theorem e12360 [Identities X] (x y z u w v5 : X) : (a x (y*(s (s (1:X) z) u)) (K w (K v5 (u*z)))) = (a x y (K (s (s (1:X) z) u) (K w v5))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (y*(s (s (1:X) z) u)) j)) (e10856 w v5 z u))) (e12359 x y (s (s (1:X) z) u) w v5))
theorem e12361 [Identities X] (x y z u w : X) : (a x (s (1:X) y) (K z (K u (w*y)))) = (a x w (K (s (s (1:X) y) w) (K z u))) :=
  (Eq.trans (Eq.symm (e12358 x w (s (1:X) y) z u (w*y))) (e12360 x w y w z u))
theorem e12362 [Identities X] (x y z u w : X) : (a x (s (1:X) y) (K z (K u (w*y)))) = (a x w (K z (K u (s (s (1:X) y) w)))) :=
  (Eq.trans (e12361 x y z u w) (congrArg (fun j : X => (a x w j)) (Eq.symm (e2590 z u (s (s (1:X) y) w)))))
theorem e12363 [Identities X] (x y z u w : X) : (a x (s (1:X) y) (K z (K u (w*y)))) = (a x w (K z (K u (w*y)))) :=
  (Eq.trans (e12362 x y z u w) (congrArg (fun j : X => (a x w j)) (e10856 z u y w)))
theorem e12364 [Identities X] (x y z u w : X) : (a x (s (1:X) (b y z)) (K u (K w z))) = (a x y (K u (K w (y*(b y z))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (s (1:X) (b y z)) (K u (K w j)))) (e3 y z))) (e12363 x (b y z) u w y))
theorem e12365 [Identities X] (x y z u w : X) : (a x (s (1:X) (b y z)) (K z (K u w))) = (a x y (K u (K w (y*(b y z))))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (s (1:X) (b y z)) j)) (e2590 u w z))) (e12364 x y z u w))
theorem e12366 [Identities X] (x y z u w : X) : (a x (s (1:X) (b y z)) (K z (K u w))) = (a x y (K u (K w z))) :=
  (Eq.trans (e12365 x y z u w) (congrArg (fun j : X => (a x y (K u (K w j)))) (e3 y z)))
theorem e12367 [Identities X] (x y z u w : X) : (a x (s (1:X) (b y z)) (K z (K u w))) = (a x y (K z (K u w))) :=
  (Eq.trans (e12366 x y z u w) (congrArg (fun j : X => (a x y j)) (e2590 u w z)))
theorem e12368 [Identities X] (x y z u w : X) : (a x (s (1:X) y) (K z (K u w))) = (a x (s z y) (K z (K u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (s (1:X) j) (K z (K u w)))) (e97 z y))) (e12367 x (s z y) z u w))
theorem e12369 [Identities X] (x y z u w : X) : (a x (s (1:X) y) (K z (K u w))) = (a x (s w y) (K w (K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (s (1:X) y) j)) (Eq.symm (e2590 z u w)))) (e12368 x y w z u))
theorem e12370 [Identities X] (x y z u w : X) : (a x (s (1:X) y) (K z (K u w))) = (a x (s w y) (K z (K u w))) :=
  (Eq.trans (e12369 x y z u w) (congrArg (fun j : X => (a x (s w y) j)) (Eq.symm (e2590 z u w))))
theorem e12371 [Identities X] (x y z u w : X) : (a x (s (1:X) y) (K z (K u w))) = (a w (s u y) (K z (K x u))) :=
  (Eq.trans (e12332 x (s (1:X) y) z u w) (e12370 w y z x u))
theorem e12372 [Identities X] (x y z u w : X) : (a x (s (1:X) y) (K z (K u w))) = (a w (s u y) (K z (K u x))) :=
  (Eq.trans (e12371 x y z u w) (congrArg (fun j : X => (a w (s u y) j)) (e3184 z x u)))
theorem e12373 [Identities X] (x y z u w : X) : (a x (s y z) (K u (K y w))) = (a x z (K u (K y w))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12320 w z u y x)) (e12372 w z u y x)))
theorem e12374 [Identities X] (x y z u w : X) : (a x (s y z) (K u (K y w))) = (a y z (K u (K x w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12373 x y z u w))) (e12307 x z u y w))
theorem e12375 [Identities X] (x y z u w : X) : (a x y (K z (K u (s w y)))) = (a y z (K x (K w u))) :=
  (Eq.trans (Eq.symm (e12357 w y z x u)) (e12374 w y z x u))
theorem e12376 [Identities X] (x y z u w : X) : (a x y (K z (K u (s w y)))) = (a y z (K w (K x u))) :=
  (Eq.trans (e12375 x y z u w) (congrArg (fun j : X => (a y z j)) (e2620 x w u)))
theorem e12377 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) (w*z))*(w*u)))) = (a x z (K y (K w (s u z)))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12340 y x z u w)) (e2620 y x ((s (s z u) (w*z))*(w*u)))))
theorem e12378 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) (w*z))*(w*u)))) = (a z y (K u (K x w))) :=
  (Eq.trans (e12377 x y z u w) (e12376 x z y w u))
theorem e12379 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) (w*z))*(w*u)))) = (a z y (K x (K w u))) :=
  (Eq.trans (e12378 x y z u w) (congrArg (fun j : X => (a z y j)) (Eq.symm (e2590 x w u))))
theorem e12380 [Identities X] (x y z u w : X) : (a x (y*z) (K u (K w y))) = (a x z (K y (K u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x (y*z) j)) (Eq.symm (e2590 u w y)))) (e11987 x y z u w))
theorem e12381 [Identities X] (x y z u w : X) : (a x (y*z) (K u (K w y))) = (a x z (K u (K w y))) :=
  (Eq.trans (e12380 x y z u w) (congrArg (fun j : X => (a x z j)) (Eq.symm (e2590 u w y))))
theorem e12382 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) (w*z))*(w*u)))) = (a y ((s u z)*z) (K x (K w (s u z)))) :=
  (Eq.symm (Eq.trans (e12381 y (s u z) z x w) (Eq.symm (e12340 x y z u w))))
theorem e12383 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) (w*z))*(w*u)))) = (a y u (K x (K w (s u z)))) :=
  (Eq.trans (e12382 x y z u w) (congrArg (fun j : X => (a y j (K x (K w (s u z))))) (e17 u z)))
theorem e12384 [Identities X] (x y z u w : X) : (a x y (K z (K u (s y w)))) = (a w x (K z (K u y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12379 z x w y u)) (e12383 z x w y u)))
theorem e12385 [Identities X] (x y z u w : X) : (a x y (K z (K u (s w y)))) = (a w x (K z (K u y))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a x y j)) (e7406 z u y w))) (e12384 x y z u w))
theorem e12386 [Identities X] (x y z u w : X) : (a x y (K z (K u (s w y)))) = (a w x (K z (K y u))) :=
  (Eq.trans (e12385 x y z u w) (congrArg (fun j : X => (a w x j)) (e3184 z u y)))
theorem e12387 [Identities X] (x y z u w : X) : (a x y (K z (K u w))) = (a u z (K x (K y w))) :=
  (Eq.trans (Eq.symm (e12386 y u z w x)) (e12376 y u z w x))
theorem e12388 [Identities X] (x y z u w : X) : ((a x y (K z (K u w)))*(K z (K x w))) = (L (K z (K x w)) u y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (K x w)))) (e12387 z u y x w))) (e11991 z u y (K x w)))
theorem e12389 [Identities X] (x y z u w : X) : ((a x y (K z (K u w)))*(K x (K z w))) = (L (K z (K x w)) u y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((a x y (K z (K u w)))*j)) (e2620 z x w))) (e12388 x y z u w))
theorem e12390 [Identities X] (x y z u w : X) : (L (K x (K y z)) u w) = (K x (K z (L y w u))) :=
  (Eq.trans (Eq.symm (e12389 y w x u z)) (e12295 y w x u z))
theorem e12391 [Identities X] (x y z u w : X) : (K x (K y (L z u w))) = (K x (K y (L z w u))) :=
  (Eq.trans (Eq.symm (e12390 x z y w u)) (e4871 x z y w u))
theorem e12392 [Identities X] (x y z u w v5 : X) : (K x (K y (L (L z u w) (s v5 (w*u)) (w*u)))) = (K x (K y (b v5 ((s v5 (w*u))*(w*(u*z)))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (e10814 z u w v5))) (e12391 x y (L z u w) (w*u) (s v5 (w*u)))))
theorem e12393 [Identities X] (x y z u w v5 : X) : (K x (K y (L (L z u w) (s v5 (w*u)) (w*u)))) = (K x (K y (s ((s v5 (w*u))*(w*(u*z))) v5))) :=
  (Eq.symm (Eq.trans (e10823 x y ((s v5 (w*u))*(w*(u*z))) v5) (Eq.symm (e12392 x y z u w v5))))
theorem e12394 [Identities X] (x y z u : X) : (K x (L (s (s y z) u) u z)) = (K x (s y (u*z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e87 y z u))) (e10250 x (s (s y z) u) u z)))
theorem e12395 [Identities X] (x y z u w : X) : (K x (K (s (s y z) u) (L w (s y z) z))) = (K x (K w (s y (u*z)))) :=
  (Eq.trans (e10825 x (s y z) u w z) (congrArg (fun j : X => (K x j)) (e12394 w y z u)))
theorem e12396 [Identities X] (x y z u w : X) : (K x (K ((s y z)*u) (L w (s y z) z))) = (K x (K w (s y ((s (1:X) u)*z)))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e11969 (s y z) u (L w (s y z) z)))) (e12395 x y z (s (1:X) u) w))
theorem e12397 [Identities X] (x y z u w : X) : (K x (K ((s y z)*u) (L w (s y z) z))) = (K x (K w ((s u z)*y))) :=
  (Eq.trans (e12396 x y z u w) (e12020 x w y u z))
theorem e12398 [Identities X] (x y z u w : X) : (K x (K y (L z (s u w) w))) = (K x (K y (L z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (Eq.symm (e7228 z u w)))) (e11996 x y z w u))
theorem e12399 [Identities X] (x y z u w : X) : (K x (K ((s y z)*u) (L w y z))) = (K x (K w ((s u z)*y))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12397 x y z u w)) (e12398 x ((s y z)*u) w y z)))
theorem e12400 [Identities X] (x y z u w : X) : (K x (K ((s y z)*u) (L w z y))) = (K x (K w ((s u z)*y))) :=
  (Eq.trans (Eq.symm (e12391 x ((s y z)*u) w y z)) (e12399 x y z u w))
theorem e12401 [Identities X] (x y z u w : X) : (K x (K y (s (z*u) w))) = (K x (K y ((s z w)*u))) :=
  (Eq.symm (Eq.trans (Eq.symm (e12400 x u w z y)) (e11999 x u w z y)))
theorem e12402 [Identities X] (x y z u w v5 : X) : (K x (K y (L (L z u w) (s v5 (w*u)) (w*u)))) = (K x (K y ((s (s v5 (w*u)) v5)*(w*(u*z))))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12393 x y z u w v5))) (e12401 x y (s v5 (w*u)) (w*(u*z)) v5))
theorem e12403 [Identities X] (x y z u w : X) : (K x (K y (s z (s u (s u w))))) = (K x (K y (s z w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y j))) (Eq.symm (e10815 z u w)))) (e11539 x y (s z w) w (s u w)))
theorem e12404 [Identities X] (x y z u w : X) : (K x (K y ((s (s z u) z)*w))) = (K x (K y (s w u))) :=
  (Eq.trans (Eq.symm (e11665 x y w z (s z u))) (e12403 x y w z u))
theorem e12405 [Identities X] (x y z u w v5 : X) : (K x (K y (L (L z u w) (s v5 (w*u)) (w*u)))) = (K x (K y (s (w*(u*z)) (w*u)))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12402 x y z u w v5))) (e12404 x y v5 (w*u) (w*(u*z))))
theorem e12406 [Identities X] (x y z u w v5 : X) : (K x (K y (L (L z u w) (s v5 (w*u)) (w*u)))) = (K x (K y (T (L z u w) (w*u)))) :=
  (Eq.trans (e12405 x y z u w v5) (congrArg (fun j : X => (K x j)) (e10813 y w u z)))
theorem e12407 [Identities X] (x y z u w v5 : X) : (K x (K y (L (L z u w) (s v5 (w*u)) (w*u)))) = (K x (K y (L z u w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12406 x y z u w v5))) (e10830 x y (L z u w) (w*u)))
theorem e12408 [Identities X] (x y z u w v5 : X) : (K x (K y (L (L z u w) v5 (w*u)))) = (K x (K y (L z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (K y (L (L z u w) j (w*u))))) (e15 v5 (w*u)))) (e12407 x y z u w (v5*(w*u))))
theorem e12409 [Identities X] (x y z u : X) : (K x (b (y*(z*u)) (y*z))) = (K x (s (1:X) (L u z y))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x (s (1:X) j))) (Eq.symm (e30 u z y)))) (e4231 x (y*z) (y*(z*u)))))
theorem e12410 [Identities X] (x y z u : X) : (K x (L (L (b y (1:X)) y z) (z*y) u)) = (K x (s (1:X) (L y z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (Eq.symm (e4155 y z u)))) (e12409 x u z y))
theorem e12411 [Identities X] (x y z u w : X) : (s (1:X) (s (1:X) (L (L (b x (1:X)) y z) u w))) = (L (L (s (1:X) x) y z) u w) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u w)) (e310 x y z))) (e309 (L (b x (1:X)) y z) u w)))
theorem e12412 [Identities X] (x y z u w v5 : X) : (K x (L (L (s (1:X) y) z u) w v5)) = (K x (L (L (b y (1:X)) z u) w v5)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12411 y z u w v5))) (e5177 x (L (L (b y (1:X)) z u) w v5)))
theorem e12413 [Identities X] (x y z u : X) : (K x (L (L (s (1:X) y) y z) (z*y) u)) = (K x (s (1:X) (L y z u))) :=
  (Eq.trans (e12412 x y y z (z*y) u) (e12410 x y z u))
theorem e12414 [Identities X] (x y z u w : X) : (K x (K y (L (L (s (1:X) z) z u) w (u*z)))) = (K x (K y (s (1:X) (L z u w)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e12413 y z u w))) (e12391 x y (L (s (1:X) z) z u) (u*z) w)))
theorem e12415 [Identities X] (x y z u w : X) : (K x (K y (L (L (s (1:X) z) z u) w (u*z)))) = (K x (K y (L z u w))) :=
  (Eq.trans (Eq.symm (Eq.symm (e12414 x y z u w))) (e4232 x y (L z u w)))
theorem e12416 [Identities X] (x y z u w : X) : (K x (K y (L (s (1:X) z) z u))) = (K x (K y (L z u w))) :=
  (Eq.trans (Eq.symm (e12408 x y (s (1:X) z) z u w)) (e12415 x y z u w))
theorem e12417 [Identities X] (x y z u w : X) : (K x (K y (L z u w))) = (K x (K y (s (1:X) z))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e10812 y z u))) (e12416 x y z u w)))
theorem e12418 [Identities X] (x y z u w : X) : (K x (K y (L z u w))) = (K z (K x y)) :=
  (Eq.trans (Eq.symm (Eq.symm (e12417 x y z u w))) (e11747 x y z))
theorem e12419 [Identities X] (x y z u w : X) : (L (K x (K y z)) u w) = (K x (K y z)) :=
  (Eq.trans (e4872 x y z u w) (e12418 y z x u w))

/-- Equational goal from nil3_2K.pf, goal 2. -/
theorem e12420 [Identities X] (x y z u w : X) : (a x y (K z (K u w))) = (1:X) :=
  (e2736 (K z (K u w)) y x (e12419 z u w y x))

/-- Equational goal from nil3_2K.pf, goal 3. -/
theorem e12421 [Identities X] (x y z u w : X) : (a (K x (K y z)) u w) = (1:X) :=
  (Eq.trans (e9065 x (K y z) u w) (e12420 x u w y z))

/-- Equational goal from aa_instances_4.pf, goal 1. -/
theorem e12422 [Identities X] (x y z u : X) : (a (a x y x) z u) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (a j z u)) (e6368 x y z u))) (e6356 x y z u))

/-- Equational goal from aa_instances_4.pf, goal 2. -/
theorem e12423 [Identities X] (x y z u : X) : (a x y (a z u z)) = (1:X) :=
  (e2736 (a z u z) y x (e8908 z u y x))

/-- Equational goal from a_instances.pf, goal 17. -/
theorem e12424 [Identities X] (x y z : X) : (K (a x y x) z) = (1:X) :=
  (e0 (a x y x) z (e5401 x y z))
theorem e12425 (x y z u : X) : (x*y) = z → (x*u) = z → y = u :=
  fun h k => canL (h.trans k.symm)
theorem e12426 (x y z : X) : x = y → (x*z) = y → (1:X) = z :=
  fun h1 h2 => (e12425 x (1:X) y z (Eq.trans (e11 x) h1) h2)
theorem e12427 [FlexibleAll X] (x y z u : X) : ((s ((s x y)*(b z u)) y)*(b z x)) = ((s x y)*(b z ((s u y)*(b z x)))) :=
  FlexibleAll.rule x y z u
theorem e12428 [FlexibleAll X] (x y z : X) : ((s x (1:X))*(b y ((s z (1:X))*(b y x)))) = ((s (x*(b y z)) (1:X))*(b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s (j*(b y z)) (1:X))*(b y x))) (e50 x))) (e12427 x (1:X) y z)))
theorem e12429 [FlexibleAll X] (x y z : X) : ((s x (1:X))*(b y ((s z (1:X))*(b y x)))) = ((x*(b y z))*(b y x)) :=
  (Eq.trans (e12428 x y z) (congrArg (fun j : X => (j*(b y x))) (e50 (x*(b y z)))))
theorem e12430 [FlexibleAll X] (x y z : X) : (x*(b y ((s z (1:X))*(b y x)))) = ((x*(b y z))*(b y x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b y ((s z (1:X))*(b y x))))) (e50 x))) (e12429 x y z))
theorem e12431 [FlexibleAll X] (x y z : X) : ((x*(b y z))*(b y x)) = (x*(b y (z*(b y x)))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b y (j*(b y x))))) (e50 z))) (e12430 x y z)))
theorem e12432 [FlexibleAll X] (x y : X) : (x*(b (1:X) (y*(b (1:X) x)))) = ((x*y)*(b (1:X) x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*(b (1:X) x))) (e10 y))) (e12431 x (1:X) y)))
theorem e12433 [FlexibleAll X] (x y : X) : (x*(b (1:X) (y*(b (1:X) x)))) = ((x*y)*x) :=
  (Eq.trans (e12432 x y) (congrArg (fun j : X => ((x*y)*j)) (e10 x)))
theorem e12434 [FlexibleAll X] (x y : X) : (x*(b (1:X) (y*x))) = ((x*y)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b (1:X) (y*j)))) (e10 x))) (e12433 x y))
theorem e12435 [FlexibleAll X] (x y : X) : ((x*y)*x) = (x*(y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e10 (y*x)))) (e12434 x y)))
theorem e12436 [FlexibleAll X] (x : X) : ((b x (1:X))*x) = (1:X) :=
  (Eq.symm (e12426 x ((x*(b x (1:X)))*x) ((b x (1:X))*x) (Eq.symm (e2072 x x)) (Eq.symm (e12435 x (b x (1:X))))))
theorem e12437 [FlexibleAll X] (x : X) : (b (b x (1:X)) (1:X)) = x :=
  (e117 (b x (1:X)) x (1:X) (e12436 x))
theorem e12438 (x y z : X) : x = y → ((1:X)*z) = y → x = z :=
  fun h1 h2 => (e12425 (1:X) x y z (Eq.trans (e8 x) h1) h2)
theorem e12439 (x y z : X) : x = y → z = y → x = z :=
  fun h1 h2 => (e12438 x y z h1 (Eq.trans (e8 z) h2))
theorem e12440 (x y : X) : (x*(b y y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e243 y)))) (e11 x))
theorem e12441 (x y z : X) : (x*(b y y)) = z → x = z :=
  fun h1 => (e18 x (b y y) z (Eq.trans h1 (Eq.symm (e12440 z y))))
theorem e12442 (x y z : X) : (b x (x*y)) = z → y = z :=
  fun h1 => (e12441 y y z (Eq.trans (Eq.symm (e2177 x y y)) h1))
theorem e12443 [Identities X] (x y z : X) : (T (b (b x y) y) (K x z)) = (T x (b x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b x y))) (e2566 x z))) (e5637 x (K x z) y)))
theorem e12444 (x y z u : X) : (x*y) = z → (y*u) = z → (T x y) = u :=
  fun h1 h2 => (Eq.symm (e2 y (T x y) z u (Eq.trans (e23 y x) h1) h2))
theorem e12445 [Identities X] (x y z : X) : (x*((K (b y (1:X)) y)*z)) = (x*(z*(K (b y (1:X)) y))) :=
  (e636 ((K (b y (1:X)) y)*z) (z*(K (b y (1:X)) y)) x (e579 y z))
theorem e12446 [Identities X] (x y : X) : ((K (b x (1:X)) x)*(y*(K x (b x (1:X))))) = (T y (K x (b x (1:X)))) :=
  (Eq.symm (e12444 y (K x (b x (1:X))) ((K x (b x (1:X)))*((y*(K x (b x (1:X))))*(K (b x (1:X)) x))) ((K (b x (1:X)) x)*(y*(K x (b x (1:X))))) (Eq.symm (e1868 x (y*(K x (b x (1:X)))))) (e12445 (K x (b x (1:X))) x (y*(K x (b x (1:X)))))))
theorem e12447 (x y : X) : x = y → (s y (1:X)) = x :=
  fun h1 => (e19 x (1:X) y (Eq.trans (e11 x) h1))
theorem e12448 (x y : X) : (x*(b x y)) = (s y (1:X)) :=
  (Eq.symm (e12447 (x*(b x y)) y (e3 x y)))
theorem e12449 (x : X) : (s x (1:X)) = ((1:X)*x) :=
  (e12447 ((1:X)*x) x (e8 x))
theorem e12450 (x y : X) : ((1:X)*x) = y → y = x :=
  fun h1 => (e24 (1:X) y x (Eq.trans (e8 y) (Eq.symm h1)))
theorem e12451 (x y : X) : (s x (1:X)) = y → y = x :=
  fun h1 => (e12450 x y (Eq.trans (Eq.symm (e12449 x)) h1))
theorem e12452 (x y z : X) : (x*(b x y)) = z → z = y :=
  fun h1 => (e12451 y z (Eq.trans (Eq.symm (e12448 x y)) h1))
theorem e12453 [Identities X] (x y z u : X) : ((K x y)*((K y x)*z)) = u → u = z :=
  fun h1 => (e12452 (K x y) z u (Eq.trans (congrArg (fun j : X => ((K x y)*j)) (e2524 x y z)) h1))
theorem e12454 [Identities X] (x y z : X) : ((K (b x (1:X)) x)*(y*(K x (b x (1:X))))) = z → z = y :=
  fun h1 => (e12453 (b x (1:X)) x y z (Eq.trans (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e944 x y)) h1))
theorem e12455 [Identities X] (x y z : X) : (T x (K y (b y (1:X)))) = z → z = x :=
  fun h1 => (e12454 y x z (Eq.trans (e12446 y x) h1))
theorem e12456 [Identities X] (x y z : X) : (T x (b x y)) = z → (b (b x y) y) = z :=
  fun h1 => (Eq.symm (e12455 (b (b x y) y) x z (Eq.trans (e12443 x y (b x (1:X))) h1)))
theorem e12457 [FlexibleAll X] (x y : X) : (L x y x) = x :=
  (e230 x y x x (e12435 x y))
theorem e12458 [Identities X] [FlexibleAll X] (x y : X) : (T x (x*y)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e12457 x y))) (e619 x y)))
theorem e12459 [Identities X] [FlexibleAll X] (x y : X) : (T x (b x y)) = (T x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (T x j)) (e3 x y))) (e12458 x (b x y))))
theorem e12460 [Identities X] [FlexibleAll X] (x y : X) : (T x y) = (b (b x y) y) :=
  (Eq.symm (e12456 x y (T x y) (e12459 x y)))
theorem e12461 [Identities X] [FlexibleAll X] (x y : X) : (T (b x y) y) = (b (T x y) y) :=
  (Eq.trans (e12460 (b x y) y) (congrArg (fun j : X => (b j y)) (Eq.symm (e12460 x y))))
theorem e12462 [Identities X] [FlexibleAll X] (x y : X) : (x*(T (b x y) y)) = (T y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e12461 x y)))) (e3799 x y))
theorem e12463 (x y z u : X) : (T x y) = z → (T u y) = z → x = u :=
  fun h k => canT (h.trans k.symm)
theorem e12464 [FlexibleAll X] (x y : X) : (T (x*y) x) = (y*x) :=
  (e25 x (y*x) (x*y) (Eq.symm (e12435 x y)))
theorem e12465 [FlexibleAll X] (x y : X) : (T (x*(s y x)) x) = y :=
  (Eq.symm (e12439 y ((s y x)*x) (T (x*(s y x)) x) (Eq.symm (e17 y x)) (e12464 x (s y x))))
theorem e12466 (x y z : X) : x = y → ((1:X)*z) = y → z = x :=
  fun h1 h2 => (e2 (1:X) x y z (Eq.trans (e8 x) h1) h2)
theorem e12467 (x y z : X) : x = y → z = y → z = x :=
  fun h1 h2 => (e12466 x y z h1 (Eq.trans (e8 z) h2))
theorem e12468 [Identities X] (x y z : X) : ((K (T x y) z)*(T x y)) = (T (T x z) y) :=
  (e12467 (T (T x z) y) (T (T x y) z) ((K (T x y) z)*(T x y)) (e63 x z y) (Eq.symm (e2563 (T x y) z)))
theorem e12469 (x y z : X) : ((s x y)*y) = z → z = x :=
  fun h1 => (e12452 (s x y) x z (Eq.trans (congrArg (fun j : X => ((s x y)*j)) (e97 x y)) h1))
theorem e12470 [Identities X] (x y z : X) : ((b x (T x y))*x) = z → (T x y) = z :=
  fun h1 => (Eq.symm (e12469 (T x y) x z (Eq.trans (congrArg (fun j : X => (j*x)) (e1128 x y)) h1)))
theorem e12471 [Identities X] (x y z : X) : ((K x y)*x) = z → (T x y) = z :=
  fun h1 => (e12470 x y z (Eq.trans (congrArg (fun j : X => (j*x)) (Eq.symm (e2348 x y))) h1))
theorem e12472 [Identities X] (x y z u : X) : (T (T x y) z) = u → (T (T x z) y) = u :=
  fun h1 => (e12471 (T x z) y u (Eq.trans (e12468 x z y) h1))
theorem e12473 [FlexibleAll X] (x y : X) : (T x y) = ((b y x)*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (e3 y x))) (e12464 y (b y x)))
theorem e12474 [FlexibleAll X] (x y : X) : (T ((b x y)*x) (b x y)) = y :=
  (Eq.symm (e12439 y (x*(b x y)) (T ((b x y)*x) (b x y)) (Eq.symm (e3 x y)) (e12464 (b x y) x)))
theorem e12475 [FlexibleAll X] (x y : X) : (T (T x y) (b y x)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j (b y x))) (Eq.symm (e12473 x y)))) (e12474 y x))
theorem e12476 [Identities X] [FlexibleAll X] (x y : X) : (T (T x (b y x)) y) = x :=
  (e12472 x y (b y x) x (e12475 x y))
theorem e12477 [Identities X] [FlexibleAll X] (x y : X) : (T x (b y x)) = (y*(s x y)) :=
  (Eq.symm (e12463 (y*(s x y)) y x (T x (b y x)) (e12465 y x) (e12476 x y)))
theorem e12478 [Identities X] [FlexibleAll X] (x y : X) : (T (x*y) y) = (x*(s (x*y) x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*y) j)) (e9 x y))) (e12477 (x*y) x))
theorem e12479 [Identities X] [FlexibleAll X] (x y : X) : (b x (x*(s (x*y) x))) = ((b x (1:X))*(T (b (b x (1:X)) y) y)) :=
  (Eq.symm (Eq.trans (e248 x y y) (congrArg (fun j : X => (b x j)) (e12478 x y))))
theorem e12480 [Identities X] [FlexibleAll X] (x y : X) : (b x (x*(s (x*y) x))) = (T y (b x (1:X))) :=
  (Eq.symm (e12439 (T y (b x (1:X))) ((b x (1:X))*(T (b (b x (1:X)) y) y)) (b x (x*(s (x*y) x))) (Eq.symm (e12462 (b x (1:X)) y)) (e12479 x y)))
theorem e12481 [Identities X] [FlexibleAll X] (x y : X) : (T x (b y (1:X))) = (s (y*x) y) :=
  (Eq.symm (e12442 y (s (y*x) y) (T x (b y (1:X))) (e12480 y x)))
theorem e12482 [Identities X] [FlexibleAll X] (x y : X) : (T (T x y) (b y (1:X))) = x :=
  (Eq.symm (e12439 x (s (y*(T x y)) y) (T (T x y) (b y (1:X))) (Eq.symm (e65 y x)) (e12481 (T x y) y)))
theorem e12483 (x y z : X) : (T x y) = (T z y) → x = z :=
  canT
theorem e12484 [Identities X] (x y z u : X) : (T (T x y) z) = (T u y) → (T x z) = u :=
  fun h1 => (e12483 (T x z) y u (Eq.trans (e63 x z y) h1))
theorem e12485 [Identities X] [FlexibleAll X] (x y z : X) : (T x y) = z → (T z (b y (1:X))) = x :=
  fun h1 => (e12484 z y (b y (1:X)) x (Eq.trans (e12482 z y) (Eq.symm h1)))
theorem e12486 [Identities X] [FlexibleAll X] (x y : X) : (T x (b y (1:X))) = (x*(K y x)) :=
  (e12485 (x*(K y x)) y x (e2592 x y))
theorem e12487 [Identities X] [FlexibleAll X] (x y : X) : (K x (b y (1:X))) = (K y x) :=
  (e12425 x (K x (b y (1:X))) (T x (b y (1:X))) (K y x) (Eq.symm (e2349 x (b y (1:X)))) (Eq.symm (e12486 x y)))
theorem e12488 [Identities X] [FlexibleAll X] (x y : X) : (K (b x (1:X)) y) = (K y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K y j)) (e12437 x))) (e12487 y (b x (1:X)))))
theorem e12489 [Identities X] (x y z : X) : (((K x y)*y)*z) = ((K x y)*(y*z)) :=
  (Eq.symm (Eq.trans (e2619 x y z) (congrArg (fun j : X => (j*z)) (e6762 x y))))
theorem e12490 [Identities X] (x y z : X) : (L x y (K z y)) = x :=
  (e230 (K z y) y x x (e12489 z y x))
theorem e12491 [Identities X] [FlexibleAll X] (x y z : X) : (L x y (K (b y (1:X)) z)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y j)) (Eq.symm (e12488 y z)))) (e12490 x y z))
theorem e12492 (x y z u : X) : (L x y z) = (L u y z) → x = u :=
  canLeft
theorem e12493 [Identities X] [FlexibleAll X] (x y z u : X) : (L x y (K (b y (1:X)) z)) = u → x = u :=
  fun h1 => (e12492 x y (K (b y (1:X)) z) u (Eq.trans h1 (Eq.symm (e12491 u y z))))
theorem e12494 (x y z : X) : (b x y) = (b z y) → x = z :=
  canB₂
theorem e12495 (x y z : X) : (b x y) = z → (s y z) = x :=
  fun h1 => (e12494 (s y z) y x (Eq.trans (e97 y z) (Eq.symm h1)))
theorem e12496 (x y : X) : (b (s x y) x) = (s y (1:X)) :=
  (Eq.symm (e12447 (b (s x y) x) y (e97 x y)))
theorem e12497 (x y z : X) : (b (s x y) x) = z → z = y :=
  fun h1 => (e12451 y z (Eq.trans (Eq.symm (e12496 x y)) h1))
theorem e12498 (x y z : X) : (b x (x*y)) = z → z = y :=
  fun h1 => (e12497 (x*y) y z (Eq.trans (congrArg (fun j : X => (b j (x*y))) (e15 x y)) h1))
theorem e12499 (x y z u : X) : (b (x*y) (x*(y*z))) = u → (L z y x) = u :=
  fun h1 => (Eq.symm (e12498 (x*y) (L z y x) u (Eq.trans (congrArg (fun j : X => (b (x*y) j)) (e37 x y z)) h1)))
theorem e12500 (x y z u : X) : (b (x*y) (x*z)) = u → (L (b y z) y x) = u :=
  fun h1 => (e12499 x y (b y z) u (Eq.trans (congrArg (fun j : X => (b (x*y) (x*j))) (e3 y z)) h1))
theorem e12501 [FlexibleAll X] (x y z u : X) : (b ((b x y)*z) (T y x)) = u → (L (b z x) z (b x y)) = u :=
  fun h1 => (e12500 (b x y) z x u (Eq.trans (congrArg (fun j : X => (b ((b x y)*z) j)) (Eq.symm (e12473 y x))) h1))
theorem e12502 [Identities X] (x y z u : X) : ((b x y)*z) = ((s y x)*((b x y)*u)) → ((s y x)*u) = z :=
  fun h1 => (e24 (b x y) ((s y x)*u) z (Eq.trans (Eq.symm (e1981 y x u)) (Eq.symm h1)))
theorem e12503 (x y z : X) : x = y → (s x z) = (s y z) :=
  congrArg (fun j : X => s j z)
theorem e12504 (x y z : X) : (s (x*(b x y)) z) = (s y z) :=
  (e12503 (x*(b x y)) y z (e3 x y))
theorem e12505 (x y z : X) : (b x (y*x)) = z → (T y x) = z :=
  fun h1 => (Eq.symm (e12497 (y*x) (T y x) z (Eq.trans (congrArg (fun j : X => (b j (y*x))) (e450 y x)) h1)))
theorem e12506 (x y z : X) : (b (K (b x y) x) ((b x y)*x)) = z → (T y (K (b x y) x)) = z :=
  fun h1 => (e12505 (K (b x y) x) y z (Eq.trans (congrArg (fun j : X => (b (K (b x y) x) j)) (e7 y x)) h1))
theorem e12507 [Identities X] (x y : X) : (b (K (b x y) x) ((b x y)*x)) = y :=
  (e117 (K (b x y) x) y ((b x y)*x) (e3452 x y))
theorem e12508 [Identities X] (x y : X) : (T x (K (b y x) y)) = x :=
  (e12506 y x x (e12507 y x))
theorem e12509 [Identities X] (x y : X) : (T (x*y) (K y x)) = (x*y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T (x*y) (K j x))) (e9 x y))) (e12508 (x*y) x))
theorem e12510 (x y : X) : (s (x*y) (T (y*x) (K x y))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (T (y*x) (K x y)))) (e6 y x))) (e450 (y*x) (K x y)))
theorem e12511 [Identities X] (x y : X) : (K x y) = (s (x*y) (y*x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*y) j)) (e12509 y x))) (e12510 x y)))
theorem e12512 [Identities X] (x y : X) : (s x ((b y x)*y)) = (K y (b y x)) :=
  (e12439 (s x ((b y x)*y)) (s (y*(b y x)) ((b y x)*y)) (K y (b y x)) (Eq.symm (e12504 y x ((b y x)*y))) (e12511 y (b y x)))
theorem e12513 [Identities X] [FlexibleAll X] (x y : X) : (K x (b x y)) = (s y (T y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s y j)) (Eq.symm (e12473 y x)))) (e12512 y x)))
theorem e12514 [Identities X] [FlexibleAll X] (x y : X) : (K x (b x y)) = (K x y) :=
  (e12439 (K x (b x y)) (s y (T y x)) (K x y) (e12513 x y) (e3296 x y))
theorem e12515 [Identities X] (x y z : X) : ((b x y)*((K x (b x y))*z)) = ((s y x)*z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((s j x)*z)) (e3 x y))) (e4572 x (b x y) z)))
theorem e12516 [Identities X] [FlexibleAll X] (x y z : X) : ((b x y)*((K x y)*z)) = ((s y x)*z) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x y)*(j*z))) (e12514 x y))) (e12515 x y z))
theorem e12517 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*((b x y)*z)) = ((s y x)*z) :=
  (Eq.symm (e12502 x y ((K x y)*((b x y)*z)) z (e12516 x y ((b x y)*z))))
theorem e12518 (x y z : X) : (s x y) = (s x z) → y = z :=
  canS₂
theorem e12519 (x y z : X) : (s x y) = z → (b z x) = y :=
  fun h1 => (e12518 x (b z x) y (Eq.trans (e165 x z) (Eq.symm h1)))
theorem e12520 [Identities X] (x y z u : X) : (b x (T (x*(s y x)) z)) = u → (s (T y z) x) = u :=
  fun h1 => (e12442 x (s (T y z) x) u (Eq.trans (congrArg (fun j : X => (b x j)) (Eq.symm (e2136 x y z))) h1))
theorem e12521 [Identities X] (x y z u : X) : (b (b x y) (T ((b x y)*x) z)) = u → (s (T y z) (b x y)) = u :=
  fun h1 => (e12520 (b x y) y z u (Eq.trans (congrArg (fun j : X => (b (b x y) (T ((b x y)*j) z))) (e165 y x)) h1))
theorem e12522 [Identities X] [FlexibleAll X] (x y : X) : (K (b x (1:X)) y) = (b (T x y) x) :=
  (Eq.symm (e12439 (b (T x y) x) (K y x) (K (b x (1:X)) y) (Eq.symm (e2347 y x)) (e12488 x y)))
theorem e12523 [Identities X] (x y z : X) : (b (T x y) x) = z → (K y x) = z :=
  fun h1 => (Eq.symm (e12498 (T x y) (K y x) z (Eq.trans (congrArg (fun j : X => (b (T x y) j)) (e2799 x y)) h1)))
theorem e12524 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x (1:X)) y) = z → (K y x) = z :=
  fun h1 => (e12523 x y z (Eq.trans (Eq.symm (e12522 x y)) h1))
theorem e12525 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x y) z) = (K z (b y x)) :=
  (Eq.symm (e12524 (b y x) z (K (b x y) z) (e2504 y x z)))
omit [Mul X] [One X] [Laws X] in
theorem e12526 (x y z : X) : x = y → y = z → x = z :=
  Eq.trans
theorem e12527 (x y z u : X) : (x*(y*(b y z))) = u → (x*z) = u :=
  fun h1 => (Eq.symm (e12452 (1:X) (x*z) u (Eq.trans (e415 (1:X) x z y) h1)))
theorem e12528 [FlexibleAll X] (x : X) : (s (1:X) x) = (b x (1:X)) :=
  (e19 (b x (1:X)) x (1:X) (e12436 x))
theorem e12529 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(x*y)) = (L y x (b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(x*y))) (e12528 x))) (e2066 x y))
theorem e12530 [Identities X] [FlexibleAll X] (x y : X) : (L (b x y) x (b x (1:X))) = ((b x (1:X))*y) :=
  (Eq.symm (e12527 (b x (1:X)) x y (L (b x y) x (b x (1:X))) (e12529 x (b x y))))
theorem e12531 [Identities X] [FlexibleAll X] (x y z : X) : (K (b x y) (L z x (b x (1:X)))) = (K ((b x (1:X))*y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e12530 x y))) (e7216 (b x y) x (b x (1:X)) z)))
theorem e12532 [Identities X] [FlexibleAll X] (x y z : X) : (K ((b x (1:X))*y) z) = (K (b x y) z) :=
  (e12526 (K ((b x (1:X))*y) z) (K (b x y) (L z x (b x (1:X)))) (K (b x y) z) (Eq.symm (e12531 x y z)) (e9072 (b x y) z x))
theorem e12533 [Identities X] [FlexibleAll X] (x y z : X) : (K ((b x (1:X))*y) z) = (K z (b y x)) :=
  (Eq.symm (e12439 (K z (b y x)) (K (b x y) z) (K ((b x (1:X))*y) z) (Eq.symm (e12525 x y z)) (e12532 x y z)))
theorem e12534 [Identities X] [FlexibleAll X] (x y z : X) : (K x (b y (b z (1:X)))) = (K (z*y) x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K (j*y) x)) (e12437 z))) (e12533 (b z (1:X)) y x)))
theorem e12535 [Identities X] [FlexibleAll X] (x y z : X) : (x*(T (b x y) z)) = (y*(K z (b y x))) :=
  (Eq.trans (e2361 x y z) (congrArg (fun j : X => (y*j)) (e12488 (b y x) z)))
theorem e12536 [Identities X] [FlexibleAll X] (x y z : X) : (b x (T (x*y) z)) = (y*(K z (b y (b x (1:X))))) :=
  (e12526 (b x (T (x*y) z)) ((b x (1:X))*(T (b (b x (1:X)) y) z)) (y*(K z (b y (b x (1:X))))) (Eq.symm (e248 x y z)) (e12535 (b x (1:X)) y z))
theorem e12537 [Identities X] [FlexibleAll X] (x y z : X) : (b x (T (x*y) z)) = (y*(K (x*y) z)) :=
  (Eq.trans (e12536 x y z) (congrArg (fun j : X => (y*j)) (e12534 z y x)))
theorem e12538 [Identities X] [FlexibleAll X] (x y z : X) : (s (T x y) (b z x)) = (z*(K ((b z x)*z) y)) :=
  (e12521 z x y (z*(K ((b z x)*z) y)) (e12537 (b z x) z y))
theorem e12539 [Identities X] [FlexibleAll X] (x y z : X) : (s (T x y) (b z x)) = (z*(K x (T y z))) :=
  (Eq.trans (e12538 x y z) (congrArg (fun j : X => (z*j)) (e5158 z x y)))
theorem e12540 [Identities X] [FlexibleAll X] (x y z : X) : (s (T x y) (b z x)) = ((K x y)*z) :=
  (Eq.symm (e12439 ((K x y)*z) (z*(K x (T y z))) (s (T x y) (b z x)) (Eq.symm (e2557 z x y)) (e12539 x y z)))
theorem e12541 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(s x z)) = (s (T x y) z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (T x y) j)) (e97 x z))) (e12540 x y (s x z))))
theorem e12542 [Identities X] [FlexibleAll X] (x y z : X) : ((K x y)*(s (T y x) z)) = (s y z) :=
  (e2616 y x (s y z) (s (T y x) z) (e12541 y x z))
theorem e12543 [Identities X] [FlexibleAll X] (x y z : X) : (s x (b y (T x z))) = ((K z x)*y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K z x)*j)) (e165 (T x z) y))) (e12542 z x (b y (T x z)))))
theorem e12544 [Identities X] [FlexibleAll X] (x y z : X) : (b ((K x y)*z) y) = (b z (T y x)) :=
  (e12519 y (b z (T y x)) ((K x y)*z) (e12543 y z x))
theorem e12545 [Identities X] [FlexibleAll X] (x y z : X) : (b ((b x y)*z) (T y x)) = (b ((s y x)*z) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b j y)) (e12517 x y z))) (e12544 x y ((b x y)*z))))
theorem e12546 [Identities X] [FlexibleAll X] (x y z : X) : (L (b x y) x (b y z)) = (b ((s z y)*x) z) :=
  (e12501 y z x (b ((s z y)*x) z) (e12545 y z x))
theorem e12547 [Identities X] [FlexibleAll X] (x y z : X) : (s x (L (b y z) y (b z x))) = ((s x z)*y) :=
  (e12495 ((s x z)*y) x (L (b y z) y (b z x)) (Eq.symm (e12546 y z x)))
theorem e12548 [Identities X] [FlexibleAll X] (x y z u : X) : (b ((s x y)*z) x) = u → (L (b z y) z (b y x)) = u :=
  fun h1 => (e12501 y x z u (Eq.trans (e12545 y x z) h1))
theorem e12549 (x y z u : X) : ((s x y)*(y*z)) = (x*u) → (L z y (s x y)) = u :=
  fun h1 => (e24 x (L z y (s x y)) u (Eq.trans (e118 x z y) h1))
theorem e12550 [Identities X] (x y z : X) : ((s (x*y) x)*(x*z)) = ((x*y)*(L z x y)) :=
  (e12439 ((s (x*y) x)*(x*z)) (y*((T x y)*z)) ((x*y)*(L z x y)) (e4573 x y z) (e6363 x y z))
theorem e12551 [Identities X] (x y z : X) : (L x y (s (y*z) y)) = (L x y z) :=
  (e12549 (y*z) y x (L x y z) (e12550 y z x))
theorem e12552 [Identities X] (x y z : X) : (L x y (s z y)) = (L x y (b y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x y (s j y))) (e3 y z))) (e12551 x y (b y z)))
theorem e12553 [Identities X] (x y z : X) : (L (b x y) x (b x z)) = (b z ((s z x)*y)) :=
  (Eq.symm (e12526 (b z ((s z x)*y)) (L (b x y) x (s z x)) (L (b x y) x (b x z)) (Eq.symm (e1016 x y z)) (e12552 (b x y) x z)))
theorem e12554 [Identities X] (x y z : X) : (x*(K (T y x) z)) = ((K y z)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e2521 y x z)))) (e23 x (K y z)))
theorem e12555 [Identities X] (x y z u : X) : (b (x*(y*(K z u))) (x*(y*(T z u)))) = (L z (y*(K z u)) x) :=
  (Eq.symm (Eq.trans (e30 z (y*(K z u)) x) (congrArg (fun j : X => (b (x*(y*(K z u))) (x*j))) (e2445 y z u))))
theorem e12556 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(y*(K z u))) (x*(y*(T u (b z (1:X)))))) = (L u (y*(K u (b z (1:X)))) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*j)) (x*(y*(T u (b z (1:X))))))) (e12487 u z))) (e12555 x y u (b z (1:X))))
theorem e12557 [Identities X] [FlexibleAll X] (x y : X) : (T x (b y x)) = (s (y*x) y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s (y*j) y)) (e12475 x y))) (e946 y x (b y x))))
theorem e12558 [Identities X] [FlexibleAll X] (x y : X) : (T x (b y (1:X))) = (T x (b y x)) :=
  (Eq.symm (e12439 (T x (b y x)) (s (y*x) y) (T x (b y (1:X))) (e12557 x y) (e12481 x y)))
theorem e12559 [Identities X] (x y z u : X) : ((x*y)*(K z (L u y x))) = (x*(y*(K z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (e3793 z u y x))) (e37 x y (K z u)))
theorem e12560 [Identities X] [FlexibleAll X] (x y z : X) : (T x y) = z → (T z (b y z)) = x :=
  fun h1 => (e12484 z y (b y z) x (Eq.trans (e12475 z y) (Eq.symm h1)))
theorem e12561 [Identities X] [FlexibleAll X] (x y : X) : (T x (b y x)) = (x*(K y x)) :=
  (e12560 (x*(K y x)) y x (e2592 x y))
theorem e12562 [Identities X] [FlexibleAll X] (x y : X) : (K x (b y x)) = (K y x) :=
  (e12425 x (K x (b y x)) (T x (b y x)) (K y x) (Eq.symm (e2349 x (b y x))) (Eq.symm (e12561 x y)))
theorem e12563 [Identities X] [FlexibleAll X] (x y z : X) : ((x*(K y z))*z) = (x*(T z (b y z))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*j)*z)) (e12562 z y))) (e2445 x z (b y z)))
theorem e12564 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*(K y z)) (x*(T z (b y z)))) = z :=
  (e117 (x*(K y z)) z (x*(T z (b y z))) (e12563 x y z))
theorem e12565 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(y*(K z u))) ((x*y)*(T (L u y x) (b z (L u y x))))) = (L u y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((x*y)*(T (L u y x) (b z (L u y x)))))) (e12559 x y z u))) (e12564 (x*y) z (L u y x)))
theorem e12566 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(y*(K z u))) ((x*y)*(T (L u y x) (b z (1:X))))) = (L u y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(K z u))) ((x*y)*j))) (Eq.symm (e12558 (L u y x) z)))) (e12565 x y z u))
theorem e12567 [Identities X] [FlexibleAll X] (x y z u : X) : (b (x*(y*(K z u))) (x*(y*(T u (b z (1:X)))))) = (L u y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (x*(y*(K z u))) j)) (e153 x y u (b z (1:X))))) (e12566 x y z u))
theorem e12568 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (y*(K x (b z (1:X)))) u) = (L x y u) :=
  (e12526 (L x (y*(K x (b z (1:X)))) u) (b (u*(y*(K z x))) (u*(y*(T x (b z (1:X)))))) (L x y u) (Eq.symm (e12556 u y z x)) (e12567 u y z x))
theorem e12569 [Identities X] [FlexibleAll X] (x y z u : X) : (L x (y*(K z x)) u) = (L x y u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x (y*j) u)) (e12487 x z))) (e12568 x y z u))
theorem e12570 [Identities X] [FlexibleAll X] (x y z u : X) : (L x ((K y x)*z) u) = (L x z u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j u)) (e12554 z y x))) (e12569 x z (T y z) u))
theorem e12571 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b y z)) = (T z u) → (T (T z y) u) = x :=
  fun h1 => (e12484 (T z y) (b y z) u x (Eq.trans (congrArg (fun j : X => (T j u)) (e12475 z y)) (Eq.symm h1)))
theorem e12572 [FlexibleAll X] (x y : X) : (a x y x) = (1:X) :=
  (Eq.symm (e12426 (x*(y*x)) ((x*y)*x) (a x y x) (Eq.symm (e12435 x y)) (e4587 x y x)))
theorem e12573 [FlexibleAll X] (x y z : X) : (b (a x y x) z) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j z)) (Eq.symm (e12572 x y)))) (e10 z))
theorem e12574 [FlexibleAll X] (x y z : X) : (x*(a y z y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e12572 y z)))) (e11 x))
theorem e12575 [FlexibleAll X] (x y z u w : X) : (b (a x y x) (z*(a u w u))) = z :=
  (Eq.symm (e12439 z (z*(a u w u)) (b (a x y x) (z*(a u w u))) (Eq.symm (e12574 z u w)) (e12573 x y (z*(a u w u)))))
theorem e12576 (x y z : X) : (b x y) = (b x z) → y = z :=
  canB₁
theorem e12577 [FlexibleAll X] (x y z u w v5 : X) : (b (a x y x) z) = u → (u*(a w v5 w)) = z :=
  fun h1 => (e12576 (a x y x) (u*(a w v5 w)) z (Eq.trans (e12575 x y u w v5) (Eq.symm h1)))
theorem e12578 [FlexibleAll X] (x y z u : X) : x = y → (y*(a z u z)) = x :=
  fun h1 => (e12577 (1:X) (1:X) x y z u (Eq.trans (e12573 (1:X) (1:X) x) h1))
theorem e12579 [FlexibleAll X] (x y : X) : (T (x*y) x) = (x*(T y x)) :=
  (Eq.symm (e12439 (x*(T y x)) (y*x) (T (x*y) x) (e23 x y) (e12464 x y)))
theorem e12580 (x y z : X) : (x*(T y x)) = z → (y*x) = z :=
  fun h1 => (Eq.symm (e12452 x (y*x) z (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e13 y x))) h1)))
theorem e12581 [FlexibleAll X] (x y z : X) : (T (x*y) x) = z → (y*x) = z :=
  fun h1 => (e12580 x y z (Eq.trans (Eq.symm (e12579 x y)) h1))
theorem e12582 [FlexibleAll X] (x y z : X) : (T x y) = z → ((b y x)*y) = z :=
  fun h1 => (e12581 y (b y x) z (Eq.trans (congrArg (fun j : X => (T j y)) (e3 y x)) h1))
theorem e12583 [Identities X] [FlexibleAll X] (x y : X) : ((b x y)*x) = (y*(K y x)) :=
  (e12582 y x (y*(K y x)) (e2349 y x))
theorem e12584 [Identities X] [FlexibleAll X] (x y : X) : (K (b x y) x) = (K y x) :=
  (e3270 x y (K y x) (e12583 x y))
theorem e12585 [Identities X] [FlexibleAll X] (x y : X) : (K (x*y) x) = (K y x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K j x)) (e9 x y))) (e12584 x (x*y))))
theorem e12586 [Identities X] [FlexibleAll X] (x y z u : X) : (K (x*y) x) = ((K y x)*(a z u z)) :=
  (Eq.symm (e12578 (K (x*y) x) (K y x) z u (e12585 x y)))
theorem e12587 [FlexibleAll X] (x y z u : X) : (x*(a y z y)) = u → x = u :=
  fun h1 => (e111 x u (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e12572 y z))) h1))
theorem e12588 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*y) x) = z → (K y x) = z :=
  fun h1 => (e12587 (K y x) (1:X) (1:X) z (Eq.trans (Eq.symm (e12586 x y (1:X) (1:X))) h1))
theorem e12589 [Identities X] [FlexibleAll X] (x y z u : X) : (K (b (L x y z) x) u) = (a z y (K x u)) :=
  (e12588 u (b (L x y z) x) (a z y (K x u)) (e9033 u x y z))
theorem e12590 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z u)) = (K (a x y z) u) :=
  (e12526 (a x y (K z u)) (K (b (L z y x) z) u) (K (a x y z) u) (Eq.symm (e12589 z y x u)) (e9040 z y x u))
theorem e12591 (x y : X) : (x*(b x ((1:X)*y))) = y :=
  (Eq.trans (Eq.symm (Eq.symm (e3 x ((1:X)*y)))) (e8 y))
theorem e12592 (x y : X) : ((s x y)*y) = ((1:X)*x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((s j y)*y)) (e12591 (1:X) x))) (e1771 (1:X) ((1:X)*x) y))
theorem e12593 (x y z : X) : ((s x y)*y) = z → x = z :=
  fun h1 => (e4773 x z (Eq.trans (Eq.symm (e12592 x y)) h1))
theorem e12594 (x y z : X) : (s (x*y) y) = z → x = z :=
  fun h1 => (e12593 x (1:X) z (Eq.trans (Eq.symm (e22 x y (1:X))) h1))
theorem e12595 (x y z : X) : (s (x*(T y x)) x) = z → y = z :=
  fun h1 => (e12594 y x z (Eq.trans (congrArg (fun j : X => (s j x)) (Eq.symm (e23 x y))) h1))
theorem e12596 [Identities X] [FlexibleAll X] (x y z : X) : (s (x*y) x) = z → (T y (b x y)) = z :=
  fun h1 => (e12595 x (T y (b x y)) z (Eq.trans (congrArg (fun j : X => (s (x*j) x)) (e12476 y x)) h1))
theorem e12597 [Identities X] [FlexibleAll X] (x y z : X) : (x*(K y x)) = z → (T x (b y x)) = z :=
  fun h1 => (e12596 y x z (Eq.trans (e2350 y x) h1))
theorem e12598 [Identities X] [FlexibleAll X] (x y z u w : X) : (x*(a y z (K u x))) = w → (T x (b (a y z u) x)) = w :=
  fun h1 => (e12597 x (a y z u) w (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e12590 y z u x))) h1))
theorem e12599 [Identities X] (x y z u w v5 : X) : (b (a x y (K z u)) w) = (v5*w) → (a x y (K u z)) = v5 :=
  fun h1 => (e18 (a x y (K u z)) w v5 (Eq.trans (Eq.symm (e8539 x y z u w)) h1))
theorem e12600 [Identities X] [FlexibleAll X] (x y z u w : X) : (b (a x y (K z u)) w) = ((K u (a x y z))*w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j w)) (Eq.symm (e12590 x y z u)))) (e2524 (a x y z) u w))
theorem e12601 [Identities X] [FlexibleAll X] (x y z u : X) : (a x y (K z u)) = (K z (a x y u)) :=
  (e12599 x y u z (1:X) (K z (a x y u)) (e12600 x y u z (1:X)))
theorem e12602 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a y z (K x u))) = (T x (a y z u)) :=
  (Eq.symm (Eq.trans (e2349 x (a y z u)) (congrArg (fun j : X => (x*j)) (Eq.symm (e12601 y z x u)))))
theorem e12603 [Identities X] [FlexibleAll X] (x y z u : X) : (x*(a y z (K u x))) = (T x (a u z y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (e9066 u z x y))) (e12602 x u z y))
theorem e12604 [Identities X] [FlexibleAll X] (x y z u : X) : (T x (b (a y z u) x)) = (T x (a u z y)) :=
  (e12598 x y z u (T x (a u z y)) (e12603 x y z u))
theorem e12605 [Identities X] [FlexibleAll X] (x y z u : X) : (T (T x (a y z u)) (a u z y)) = x :=
  (e12571 x (a y z u) x (a u z y) (e12604 x y z u))
theorem e12606 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a z u (K y w))) = (x*(T y (a z u w))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e12601 z u y w)))) (e2442 x y (a z u w)))
theorem e12607 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a y z (K u w))) = (x*(T y (a w z u))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((x*y)*j)) (Eq.symm (e9066 y z u w)))) (e12606 x y w z u))
theorem e12608 [Identities X] (x y z u : X) : (a (K x y) z u) = (a u z (K y x)) :=
  (e12526 (a (K x y) z u) (a y z (K x u)) (a u z (K y x)) (e9057 x y z u) (e9066 y z x u))
theorem e12609 (x y z : X) : (x*(b x y)) = z → y = z :=
  fun h1 => (e111 y z (Eq.trans (Eq.symm (e35 x y)) h1))
theorem e12610 (x y z u : X) : ((x*(y*z))*(a x y z)) = u → ((x*y)*z) = u :=
  fun h1 => (e12609 (x*(y*z)) ((x*y)*z) u (Eq.trans (congrArg (fun j : X => ((x*(y*z))*j)) (Eq.symm (e267 x y z))) h1))
theorem e12611 (x y z : X) : ((1:X)*x) = y → z = y → x = z :=
  fun h1 h2 => (e12425 (1:X) x y z h1 (Eq.trans (e8 z) h2))
theorem e12612 (x y z u : X) : (x*y) = z → (u*y) = z → x = u :=
  fun h k => canR (h.trans k.symm)
theorem e12613 [Identities X] (x y z : X) : (((T x y)*z)*(K y (T x z))) = (x*z) :=
  (Eq.symm (e12612 (x*z) (T (T x z) y) (((T x y)*z)*(T x z)) (((T x y)*z)*(K y (T x z))) (Eq.symm (e4246 x y z)) (e2473 ((T x y)*z) y (T x z))))
theorem e12614 [Identities X] (x y z : X) : (b (x*y) ((y*x)*z)) = ((K y x)*z) :=
  (e117 (x*y) ((K y x)*z) ((y*x)*z) (e4058 x y z))
theorem e12615 [Identities X] (x y z : X) : ((K (T x y) z)*(K y (T x z))) = (b (z*(T x y)) (x*z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b (z*(T x y)) j)) (e12613 x y z))) (e12614 z (T x y) (K y (T x z)))))
theorem e12616 [Identities X] (x y z : X) : ((K x (T y z))*(K z (T x y))) = (b (y*(T x z)) (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(K z (T x y)))) (e2562 x z y))) (e12615 x z y))
theorem e12617 [Identities X] (x y z : X) : ((K x y)*(K (K x y) z)) = (K x (T y z)) :=
  (e12439 ((K x y)*(K (K x y) z)) (T (K x y) z) (K x (T y z)) (Eq.symm (e2349 (K x y) z)) (e2558 x y z))
theorem e12618 [Identities X] (x y z : X) : ((K x y)*(K y (K z x))) = (K x (T y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x y)*j)) (e2588 x y z))) (e12617 x y z))
theorem e12619 [Identities X] (x y z : X) : ((K x (T y z))*(T (K z x) y)) = ((K x y)*(K z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(T (K z x) y))) (e12618 x y z))) (e2473 (K x y) y (K z x)))
theorem e12620 [Identities X] (x y z : X) : ((K x (T y z))*(K z (T x y))) = ((K x y)*(K z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K x (T y z))*j)) (Eq.symm (e2558 z x y)))) (e12619 x y z))
theorem e12621 [Identities X] (x y z : X) : (b (x*(T y z)) (y*x)) = ((K y x)*(K z y)) :=
  (e12526 (b (x*(T y z)) (y*x)) ((K y (T x z))*(K z (T y x))) ((K y x)*(K z y)) (Eq.symm (e12616 y x z)) (e12620 y x z))
theorem e12622 [Identities X] (x y z u w : X) : (b ((L x y z)*(T u x)) (u*(L x y z))) = w → (K (u*x) (u*(L x y z))) = w :=
  fun h1 => (e12523 (u*(L x y z)) (u*x) w (Eq.trans (congrArg (fun j : X => (b j (u*(L x y z)))) (e9016 u x y z)) h1))
theorem e12623 [Identities X] (x y z u w : X) : ((K x (L y z u))*(K y x)) = w → (K (x*y) (x*(L y z u))) = w :=
  fun h1 => (e12622 y z u x w (Eq.trans (e12621 (L y z u) x y) h1))
theorem e12624 [Identities X] (x y z u w : X) : (a x y (K z u)) = w → (K (u*z) (u*(L z y x))) = w :=
  fun h1 => (e12623 u z y x w (Eq.trans (e7210 u z y x) h1))
theorem e12625 [Identities X] (x y z : X) : (b x (T x y)) = z → (K x y) = z :=
  fun h1 => (Eq.symm (e12498 x (K x y) z (Eq.trans (congrArg (fun j : X => (b x j)) (Eq.symm (e2349 x y))) h1)))
theorem e12626 [Identities X] [FlexibleAll X] (x y z u : X) : (b x y) = (z*(K u (b z (b x (1:X))))) → (T (x*z) u) = y :=
  fun h1 => (e12576 x (T (x*z) u) y (Eq.trans (e12536 x z u) (Eq.symm h1)))
theorem e12627 [Identities X] [FlexibleAll X] (x y z : X) : (b x (T (x*y) z)) = (y*(K z (b (x*y) (1:X)))) :=
  (Eq.trans (e12537 x y z) (congrArg (fun j : X => (y*j)) (Eq.symm (e12487 z (x*y)))))
theorem e12628 [Identities X] [FlexibleAll X] (x y z : X) : (x*(K y (L (b x (b z (1:X))) x z))) = (b z (T (z*x) y)) :=
  (Eq.symm (Eq.trans (e12627 z x y) (congrArg (fun j : X => (x*(K y j))) (Eq.symm (e212 x z (1:X))))))
theorem e12629 [Identities X] [FlexibleAll X] (x y z : X) : (x*(K (L y x z) (b x (b z (1:X))))) = (b z (T (z*x) y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e7216 y x z (b x (b z (1:X))))))) (e12628 x y z))
theorem e12630 [Identities X] [FlexibleAll X] (x y z : X) : (T (x*y) (L z y x)) = (T (x*y) z) :=
  (e12626 x (T (x*y) z) y (L z y x) (Eq.symm (e12629 y z x)))
theorem e12631 [Identities X] [FlexibleAll X] (x y z : X) : (b (x*y) (T (x*y) z)) = (K (x*y) (L z y x)) :=
  (Eq.symm (Eq.trans (e2348 (x*y) (L z y x)) (congrArg (fun j : X => (b (x*y) j)) (e12630 x y z))))
theorem e12632 [Identities X] [FlexibleAll X] (x y z : X) : (K (x*y) (L z y x)) = (K (x*y) z) :=
  (Eq.symm (e12625 (x*y) z (K (x*y) (L z y x)) (e12631 x y z)))
theorem e12633 [Identities X] (x y z u : X) : ((K x y)*(a z u (K y x))) = (K x (L y u z)) :=
  (e12526 ((K x y)*(a z u (K y x))) (L (K x y) u z) (K x (L y u z)) (e3667 x y z u) (e3793 x y u z))
theorem e12634 [Identities X] [FlexibleAll X] (x y z : X) : (a x y (K z (x*y))) = (1:X) :=
  (Eq.symm (e12426 (K (x*y) z) (K (x*y) (L z y x)) (a x y (K z (x*y))) (Eq.symm (e12632 x y z)) (e12633 (x*y) z x y)))
theorem e12635 [Identities X] [FlexibleAll X] (x y z : X) : (K ((x*y)*z) ((x*y)*(L z y x))) = (1:X) :=
  (e12624 x y z (x*y) (1:X) (e12634 x y z))
theorem e12636 [Identities X] [FlexibleAll X] (x y z : X) : (K ((x*y)*z) (x*(y*z))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K ((x*y)*z) j)) (e37 x y z))) (e12635 x y z))
theorem e12637 [FlexibleAll X] (x y : X) : (R x y x) = x :=
  (e830 x y x x (e12435 x y))
theorem e12638 [Identities X] [FlexibleAll X] (x y z u : X) : (L (R x y z) u x) = (R x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (R j y z)) (e12457 x u))) (e168 x u x y z)))
theorem e12639 [Identities X] [FlexibleAll X] (x y z : X) : (L (R x y x) z x) = x :=
  (Eq.symm (e12439 x (R x y x) (L (R x y x) z x) (Eq.symm (e12637 x y)) (e12638 x y x z)))
theorem e12640 [Identities X] [FlexibleAll X] (x y z : X) : (b x ((x*y)*x)) = (y*(R x z x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((x*y)*j))) (e12639 x z y))) (e2156 x y (R x z x)))
theorem e12641 [Identities X] [FlexibleAll X] (x y z : X) : (x*(R y z y)) = (T (y*x) y) :=
  (Eq.symm (e12505 y (y*x) (x*(R y z y)) (e12640 y x z)))
theorem e12642 (x y z : X) : (b x y) = z → (x*z) = y :=
  fun h1 => (e12576 x (x*z) y (Eq.trans (e9 x z) (Eq.symm h1)))
theorem e12643 [FlexibleAll X] (x y z u w : X) : ((a x y x)*z) = (z*(a u w u)) :=
  (e12642 (a x y x) (z*(a u w u)) z (e12575 x y z u w))
theorem e12644 [FlexibleAll X] (x y z u : X) : (T (x*y) x) = ((y*x)*(a z u z)) :=
  (Eq.symm (e12439 ((y*x)*(a z u z)) (y*x) (T (x*y) x) (e12574 (y*x) z u) (e12464 x y)))
theorem e12645 [FlexibleAll X] (x y z u : X) : (T (x*y) x) = ((a z u z)*(y*x)) :=
  (Eq.symm (e12439 ((a z u z)*(y*x)) ((y*x)*(a (1:X) (1:X) (1:X))) (T (x*y) x) (e12643 z u (y*x) (1:X) (1:X)) (e12644 x y (1:X) (1:X))))
theorem e12646 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y x) = ((a z u z)*x) :=
  (e12425 (a z u z) (R x y x) (T (x*(a z u z)) x) ((a z u z)*x) (e12641 (a z u z) x y) (Eq.symm (e12645 x (a z u z) z u)))
theorem e12647 [Identities X] [FlexibleAll X] (x y z u w : X) : ((a x y x)*(z*u)) = (z*(R u w u)) :=
  (Eq.symm (e12526 (z*(R u w u)) (T (u*z) u) ((a x y x)*(z*u)) (e12641 z u w) (e12645 u z x y)))
theorem e12648 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y x)*(z*u)) = (z*((a w v5 w)*u)) :=
  (Eq.trans (e12647 x y z u (1:X)) (congrArg (fun j : X => (z*j)) (e12646 u (1:X) w v5)))
theorem e12649 (x y z u : X) : (x*(b y (y*z))) = u → (x*z) = u :=
  fun h1 => (e12527 x (1:X) z u (Eq.trans (congrArg (fun j : X => (x*j)) (Eq.symm (e2177 y z (1:X)))) h1))
theorem e12650 (x y z u : X) : (((s x y)*y)*z) = u → (x*z) = u :=
  fun h1 => (Eq.symm (e12469 (x*z) z u (Eq.trans (congrArg (fun j : X => (j*z)) (e22 x z y)) h1)))
theorem e12651 [Identities X] [FlexibleAll X] (x y z u w : X) : ((x*y)*(a z u z)) = (x*(R y w y)) :=
  (e12439 ((x*y)*(a z u z)) (T (y*x) y) (x*(R y w y)) (Eq.symm (e12644 y x z u)) (e12641 x y w))
theorem e12652 [Identities X] [FlexibleAll X] (x y z u w : X) : ((s x y)*(R y z y)) = (x*(a u w u)) :=
  (Eq.symm (e12650 x y (a u w u) ((s x y)*(R y z y)) (e12651 (s x y) y u w z)))
theorem e12653 [Identities X] [FlexibleAll X] (x y z u w : X) : ((R x y x)*(b x z)) = (z*(a u w u)) :=
  (Eq.symm (e12439 (z*(a u w u)) ((s z x)*(R x y x)) ((R x y x)*(b x z)) (Eq.symm (e12652 z x y u w)) (e5416 x y z)))
theorem e12654 [Identities X] [FlexibleAll X] (x y z u w : X) : ((R x y x)*z) = ((x*z)*(a u w u)) :=
  (e12649 (R x y x) x z ((x*z)*(a u w u)) (e12653 x y (x*z) u w))
theorem e12655 [Identities X] (x y z : X) : (s (x*(a y z y)) x) = (a y z y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s (x*(a y z y)) j)) (e6354 x y z))) (e450 x (a y z y)))
theorem e12656 [Identities X] [FlexibleAll X] (x y z u w : X) : (a x y x) = (s ((R z u z)*w) (z*w)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (s j (z*w))) (Eq.symm (e12654 z u w x y)))) (e12655 (z*w) x y)))
theorem e12657 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R (a x y x) (z*u) w) = (s (((R z v5 z)*u)*w) ((z*u)*w)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R j (z*u) w)) (Eq.symm (e12656 x y z v5 u)))) (e49 ((R z v5 z)*u) (z*u) w))
theorem e12658 (x y z u : X) : (R x y z) = (R u y z) → x = u :=
  canRight
theorem e12659 [Identities X] (x y z u w v5 : X) : (R (R x y z) u w) = (R v5 y z) → (R x u w) = v5 :=
  fun h1 => (e12658 (R x u w) y z v5 (Eq.trans (e547 x u w y z) h1))
theorem e12660 [Identities X] [FlexibleAll X] (x y z u : X) : (R x y (R x z u)) = x :=
  (e12659 x z u y (R x z u) x (e12637 (R x z u) y))
theorem e12661 [Identities X] [FlexibleAll X] (x y z u w : X) : (R x y (R x z u)) = (R x w x) :=
  (Eq.symm (e12439 (R x w x) x (R x y (R x z u)) (e12637 x w) (e12660 x y z u)))
theorem e12662 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y x) = (s ((R (R z u w) v5 (R z u w))*(u*w)) ((z*u)*w)) :=
  (Eq.trans (e12656 x y (R z u w) v5 (u*w)) (congrArg (fun j : X => (s ((R (R z u w) v5 (R z u w))*(u*w)) j)) (e72 z u w)))
theorem e12663 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y x) = (s (((R z u (R z w v5))*w)*v5) ((z*w)*v5)) :=
  (Eq.trans (e12662 x y z w v5 u) (congrArg (fun j : X => (s j ((z*w)*v5))) (e921 z w v5 u (R z w v5))))
theorem e12664 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (a x y x) = (s (((R z u z)*w)*v5) ((z*w)*v5)) :=
  (Eq.trans (e12663 x y z (1:X) w v5) (congrArg (fun j : X => (s ((j*w)*v5) ((z*w)*v5))) (e12661 z (1:X) w v5 u)))
theorem e12665 [Identities X] [FlexibleAll X] (x y z u w v5 v6 : X) : (R (a x y x) (z*u) w) = (a v5 v6 v5) :=
  (e12439 (R (a x y x) (z*u) w) (s (((R z (1:X) z)*u)*w) ((z*u)*w)) (a v5 v6 v5) (e12657 x y z u w (1:X)) (e12664 v5 v6 z (1:X) u w))
theorem e12666 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : (R (a x y x) z u) = (a w v5 w) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (R (a x y x) j u)) (e8 z))) (e12665 x y (1:X) z u w v5))
theorem e12667 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y x)*(z*u)) = (((a w v5 w)*z)*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(z*u))) (e12666 w v5 z u x y))) (e72 (a w v5 w) z u))
theorem e12668 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((a x y x)*(z*u)) = ((z*(a w v5 w))*u) :=
  (Eq.trans (e12667 x y z u w v5) (congrArg (fun j : X => (j*u)) (e5398 w v5 z)))
theorem e12669 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((x*(a y z y))*u) = (x*((a w v5 w)*u)) :=
  (Eq.symm (e12526 (x*((a w v5 w)*u)) ((a (1:X) (1:X) (1:X))*(x*u)) ((x*(a y z y))*u) (Eq.symm (e12648 (1:X) (1:X) x u w v5)) (e12668 (1:X) (1:X) x u y z)))
theorem e12670 [Identities X] [FlexibleAll X] (x y z u w : X) : ((K (x*y) x)*z) = ((K y x)*((a u w u)*z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*z)) (Eq.symm (e12586 x y (1:X) (1:X))))) (e12669 (K y x) (1:X) (1:X) z u w))
theorem e12671 [Identities X] [FlexibleAll X] (x y z u w v5 : X) : ((K (a x y z) (x*(y*z)))*((a u w u)*v5)) = ((K ((x*y)*z) (x*(y*z)))*v5) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K j (x*(y*z)))*v5)) (e4587 x y z))) (e12670 (x*(y*z)) (a x y z) v5 u w)))
theorem e12672 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (a x y z) (x*(y*z)))*((1:X)*u)) = ((K ((x*y)*z) (x*(y*z)))*u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (a x y z) (x*(y*z)))*(j*u))) (e12572 (1:X) (1:X)))) (e12671 x y z (1:X) (1:X) u))
theorem e12673 [Identities X] [FlexibleAll X] (x y z u : X) : ((K ((x*y)*z) (x*(y*z)))*u) = ((K (a x y z) (x*(y*z)))*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (a x y z) (x*(y*z)))*j)) (e8 u))) (e12672 x y z u)))
theorem e12674 [Identities X] [FlexibleAll X] (x y z u : X) : ((K (a x y z) (x*(y*z)))*u) = ((1:X)*u) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*u)) (e12636 x y z))) (e12673 x y z u)))
theorem e12675 [Identities X] [FlexibleAll X] (x y z : X) : (a x y z) = (s ((x*y)*z) (x*(y*z))) :=
  (Eq.symm (e12611 (s ((x*y)*z) (x*(y*z))) ((K (a x y z) (x*(y*z)))*(s ((x*y)*z) (x*(y*z)))) (a x y z) (Eq.symm (e12674 x y z (s ((x*y)*z) (x*(y*z))))) (Eq.symm (e7449 x y z))))
theorem e12676 [Identities X] [FlexibleAll X] (x y z : X) : (b (a x y z) ((x*y)*z)) = (x*(y*z)) :=
  (e12519 ((x*y)*z) (x*(y*z)) (a x y z) (Eq.symm (e12675 x y z)))
theorem e12677 (x y z : X) : (s x (b y x)) = z → y = z :=
  fun h1 => (e12594 y (b y x) z (Eq.trans (congrArg (fun j : X => (s j (b y x))) (e3 y x)) h1))
theorem e12678 [Identities X] [FlexibleAll X] (x y z u : X) : (s ((x*y)*z) (x*(y*z))) = u → (a x y z) = u :=
  fun h1 => (e12677 ((x*y)*z) (a x y z) u (Eq.trans (congrArg (fun j : X => (s ((x*y)*z) j)) (e12676 x y z)) h1))
theorem e12679 [Identities X] [FlexibleAll X] (x y z u : X) : (R (b x (R x y z)) x (y*z)) = u → (a x y z) = u :=
  fun h1 => (e12678 x y z u (Eq.trans (Eq.symm (e7368 x y z)) h1))
theorem e12680 (x y : X) : (x*((s (1:X) y)*y)) = x :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (x*j)) (Eq.symm (e17 (1:X) y)))) (e11 x))
theorem e12681 (x y z u : X) : ((R x y z)*(y*z)) = u → ((x*y)*z) = u :=
  fun h1 => (Eq.symm (e12469 ((x*y)*z) (y*z) u (Eq.trans (congrArg (fun j : X => (j*(y*z))) (Eq.symm (e48 x y z))) h1)))
theorem e12682 (x y z : X) : (R x (s (1:X) y) y) = z → ((x*(s (1:X) y))*y) = z :=
  fun h1 => (e12681 x (s (1:X) y) y z (Eq.trans (e12680 (R x (s (1:X) y) y) y) h1))
theorem e12683 [FlexibleAll X] (x y : X) : (R x y x) = (b (b x (1:X)) (1:X)) :=
  (e12439 (R x y x) x (b (b x (1:X)) (1:X)) (e12637 x y) (e12437 x))
theorem e12684 [FlexibleAll X] (x : X) : ((x*(s (1:X) x))*x) = (b (b x (1:X)) (1:X)) :=
  (e12682 x x (b (b x (1:X)) (1:X)) (e12683 x (s (1:X) x)))
theorem e12685 [FlexibleAll X] (x : X) : (K (b x (1:X)) x) = (1:X) :=
  (Eq.symm (e12426 (1:X) ((b x (1:X))*x) (K (b x (1:X)) x) (Eq.symm (e12436 x)) (e7 (1:X) x)))
theorem e12686 [FlexibleAll X] (x : X) : (K x (b x (1:X))) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j (b x (1:X)))) (e12437 x))) (e12685 (b x (1:X))))
theorem e12687 [FlexibleAll X] (x y : X) : (b x (K y (b y (1:X)))) = (s (1:X) x) :=
  (Eq.symm (Eq.trans (e12528 x) (congrArg (fun j : X => (b x j)) (Eq.symm (e12686 y)))))
theorem e12688 [FlexibleAll X] (x y : X) : (K x (b x (1:X))) = (y*(s (1:X) y)) :=
  (Eq.symm (e12642 y (K x (b x (1:X))) (s (1:X) y) (e12687 y x)))
theorem e12689 [Identities X] [FlexibleAll X] (x y z : X) : ((K (b x (1:X)) x)*((y*(s (1:X) y))*z)) = z :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*(j*z))) (e12688 x y))) (e2615 (b x (1:X)) x z))
theorem e12690 [Identities X] [FlexibleAll X] (x y : X) : ((K (b x (1:X)) x)*(b (b y (1:X)) (1:X))) = y :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((K (b x (1:X)) x)*j)) (e12684 y))) (e12689 x y y))
theorem e12691 [Identities X] [FlexibleAll X] (x y z : X) : (L x (b (b y (1:X)) (1:X)) z) = (L x y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L x j z)) (e12690 x y))) (e12570 x (b x (1:X)) (b (b y (1:X)) (1:X)) z)))
theorem e12692 [Identities X] [FlexibleAll X] (x y : X) : (L (T x y) y (b y (1:X))) = ((b y (1:X))*(x*y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y (1:X))*j)) (e23 y x))) (e12529 y (T x y))))
theorem e12693 [Identities X] [FlexibleAll X] (x y : X) : (s (L x y (b y (1:X))) (y*x)) = (b y (1:X)) :=
  (e19 (b y (1:X)) (y*x) (L x y (b y (1:X))) (e12529 y x))
theorem e12694 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*(x*y)) = z → (L y x (b x (1:X))) = z :=
  fun h1 => (e12593 (L y x (b x (1:X))) (x*y) z (Eq.trans (congrArg (fun j : X => (j*(x*y))) (e12693 y x)) h1))
theorem e12695 [Identities X] [FlexibleAll X] (x y z : X) : ((b x (1:X))*(T y (b x y))) = z → (L (s y x) x (b x (1:X))) = z :=
  fun h1 => (e12694 x (s y x) z (Eq.trans (congrArg (fun j : X => ((b x (1:X))*j)) (Eq.symm (e12477 y x))) h1))
theorem e12696 [Identities X] [FlexibleAll X] (x y : X) : ((b x (1:X))*(T y (b x y))) = (y*(b x (1:X))) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((b x (1:X))*j)) (e12558 y x))) (e23 (b x (1:X)) y))
theorem e12697 [Identities X] [FlexibleAll X] (x y : X) : (L (s x y) y (b y (1:X))) = (x*(b y (1:X))) :=
  (e12695 y x (x*(b y (1:X))) (e12696 y x))
theorem e12698 [Identities X] [FlexibleAll X] (x y : X) : ((x*y)*(b y (1:X))) = (L x y (b y (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y (b y (1:X)))) (e15 x y))) (e12697 (x*y) y)))
theorem e12699 [Identities X] [FlexibleAll X] (x y : X) : (((1:X)*(b x (y*x)))*(b x (1:X))) = ((1:X)*(b x (L y x (b x (1:X))))) :=
  (Eq.trans (e12431 (1:X) x (y*x)) (congrArg (fun j : X => ((1:X)*(b x j))) (e12698 y x)))
theorem e12700 [Identities X] [FlexibleAll X] (x y : X) : ((1:X)*(b x (L y x (b x (1:X))))) = (((1:X)*(T y x))*(b x (1:X))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (((1:X)*j)*(b x (1:X)))) (Eq.symm (e13 y x)))) (e12699 x y)))
theorem e12701 [Identities X] [FlexibleAll X] (x y : X) : ((1:X)*(b x (L y x (b x (1:X))))) = ((T y x)*(b x (1:X))) :=
  (Eq.trans (e12700 x y) (congrArg (fun j : X => (j*(b x (1:X)))) (e8 (T y x))))
theorem e12702 [Identities X] [FlexibleAll X] (x y : X) : ((T x y)*(b y (1:X))) = ((b y (1:X))*x) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => ((b y (1:X))*j)) (e12482 x y))) (e23 (b y (1:X)) (T x y))))
theorem e12703 [Identities X] [FlexibleAll X] (x y : X) : (b x (L y x (b x (1:X)))) = ((b x (1:X))*y) :=
  (e12611 (b x (L y x (b x (1:X)))) ((T y x)*(b x (1:X))) ((b x (1:X))*y) (e12701 x y) (Eq.symm (e12702 y x)))
theorem e12704 [Identities X] [FlexibleAll X] (x y : X) : (T (L x y (b y (1:X))) y) = (((b y (1:X))*x)*y) :=
  (Eq.trans (e12473 (L x y (b y (1:X))) y) (congrArg (fun j : X => (j*y)) (e12703 y x)))
theorem e12705 [Identities X] [FlexibleAll X] (x y : X) : (L (T x y) y (b y (1:X))) = (((b y (1:X))*x)*y) :=
  (e12526 (L (T x y) y (b y (1:X))) (T (L x y (b y (1:X))) y) (((b y (1:X))*x)*y) (e41 x y y (b y (1:X))) (e12704 x y))
theorem e12706 [Identities X] [FlexibleAll X] (x y : X) : (((b x (1:X))*y)*x) = ((b x (1:X))*(y*x)) :=
  (Eq.symm (e12526 ((b x (1:X))*(y*x)) (L (T y x) x (b x (1:X))) (((b x (1:X))*y)*x) (Eq.symm (e12692 y x)) (e12705 y x)))
theorem e12707 [Identities X] [FlexibleAll X] (x y : X) : (L x y (b x (1:X))) = x :=
  (e230 (b x (1:X)) y x x (e12706 x y))
theorem e12708 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (1:X)) y x) = (b x (1:X)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (1:X)) y j)) (e12437 x))) (e12707 (b x (1:X)) y))
theorem e12709 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) u x) = ((b x (1:X))*(R (b (L (b x (1:X)) u x) (1:X)) y z)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(R (b (L (b x (1:X)) u x) (1:X)) y z))) (e12708 x u))) (e288 (b x (1:X)) u x y z)))
theorem e12710 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) u x) = ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) :=
  (Eq.trans (e12709 x y z u) (congrArg (fun j : X => ((b x (1:X))*(R (b j (1:X)) y z))) (e12708 x u)))
theorem e12711 [Identities X] [FlexibleAll X] (x y z u : X) : (L ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) u x) = (b x (R x y z)) :=
  (Eq.symm (e12439 (b x (R x y z)) ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) (L ((b x (1:X))*(R (b (b x (1:X)) (1:X)) y z)) u x) (Eq.symm (e1368 x y z)) (e12710 x y z u)))
theorem e12712 [Identities X] [FlexibleAll X] (x y z u : X) : (L (b x (R x y z)) u x) = (b x (R x y z)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j u x)) (e1368 x y z))) (e12711 x y z u))
theorem e12713 [Identities X] [FlexibleAll X] (x y z u w : X) : (L x y z) = (b z (R z u w)) → (b z (R z u w)) = x :=
  fun h1 => (e12492 (b z (R z u w)) y z x (Eq.trans (e12712 z u w y) (Eq.symm h1)))
theorem e12714 [Identities X] [FlexibleAll X] (x y z u : X) : (L (L (b x (1:X)) y z) u x) = (L (b x (1:X)) y z) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L j y z)) (e12708 x u))) (e190 (b x (1:X)) u x y z)))
theorem e12715 [Identities X] [FlexibleAll X] (x y z : X) : (L (b (x*y) x) z y) = (L (b y (1:X)) y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z y)) (e38 y x))) (e12714 y y x z))
theorem e12716 [Identities X] [FlexibleAll X] (x y z : X) : (L (L (b (T (x*y) x) y) (T (x*y) x) x) z x) = (L (b x (1:X)) x (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z x)) (Eq.symm (e493 (x*y) x y)))) (e12715 (x*y) x z))
theorem e12717 [Identities X] [FlexibleAll X] (x y z : X) : (L (L (b (x*y) x) (T (y*x) y) y) z y) = (L (b y (1:X)) y (y*x)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L (L (b j x) (T (y*x) y) y) z y)) (e12464 y x))) (e12716 y x z))
theorem e12718 [Identities X] [FlexibleAll X] (x y z : X) : (L (L (b x (1:X)) x y) z x) = (L (b x (1:X)) x (x*y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (L j z x)) (e12715 y x (T (x*y) x)))) (e12717 y x z))
theorem e12719 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (1:X)) x (x*y)) = (L (b x (1:X)) x y) :=
  (Eq.symm (e12526 (L (b x (1:X)) x y) (L (L (b x (1:X)) x y) (1:X) x) (L (b x (1:X)) x (x*y)) (Eq.symm (e12714 x x y (1:X))) (e12718 x y (1:X))))
theorem e12720 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (1:X)) x (b x y)) = (L (b x (1:X)) x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (L (b x (1:X)) x j)) (e3 x y))) (e12719 x (b x y))))
theorem e12721 [FlexibleAll X] (x y : X) : (L (b x (1:X)) x (b x y)) = (b (T y x) (b x y)) :=
  (Eq.trans (e38 x (b x y)) (congrArg (fun j : X => (b j (b x y))) (Eq.symm (e12473 y x))))
theorem e12722 [Identities X] (x y : X) : (K x (b x (y*x))) = (K x y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e13 y x))) (e2801 x y))
theorem e12723 [Identities X] [FlexibleAll X] (x y : X) : (K x (y*x)) = (K x y) :=
  (e12526 (K x (y*x)) (K x (b x (y*x))) (K x y) (Eq.symm (e12514 x (y*x))) (e12722 x y))
theorem e12724 [Identities X] [FlexibleAll X] (x y : X) : (K x (s y x)) = (K x y) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (K x j)) (e17 y x))) (e12723 x (s y x))))
theorem e12725 [Identities X] [FlexibleAll X] (x y : X) : ((K x y)*(b x y)) = (s y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (j*(b x y))) (e12724 x y))) (e8110 x y))
theorem e12726 [Identities X] [FlexibleAll X] (x y : X) : (b (T x y) (b y x)) = (b x (s x y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e12725 y x))) (e4992 x y (b y x))))
theorem e12727 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (1:X)) x (b x y)) = (b y (s y x)) :=
  (e12526 (L (b x (1:X)) x (b x y)) (b (T y x) (b x y)) (b y (s y x)) (e12721 x y) (e12726 y x))
theorem e12728 [Identities X] [FlexibleAll X] (x y : X) : (L (b x (1:X)) x y) = (b y (s y x)) :=
  (e12526 (L (b x (1:X)) x y) (L (b x (1:X)) x (b x y)) (b y (s y x)) (Eq.symm (e12720 x y)) (e12727 x y))
theorem e12729 [Identities X] [FlexibleAll X] (x y : X) : (L (b (b x y) (1:X)) (b x y) y) = (b y x) :=
  (Eq.trans (e12728 (b x y) y) (congrArg (fun j : X => (b y j)) (e165 y x)))
theorem e12730 [Identities X] [FlexibleAll X] (x y z : X) : (b (b (R x y z) x) (1:X)) = (b x (R x y z)) :=
  (Eq.symm (e12713 (b (b (R x y z) x) (1:X)) (b (R x y z) x) x y z (e12729 (R x y z) x)))
theorem e12731 [FlexibleAll X] (x y : X) : (b x (1:X)) = y → (b y (1:X)) = x :=
  fun h1 => (e12519 (1:X) x y (Eq.trans (e12528 x) h1))
theorem e12732 [Identities X] [FlexibleAll X] (x y : X) : (x*((b x (1:X))*y)) = (L y x (b x (1:X))) :=
  (e12642 x (L y x (b x (1:X))) ((b x (1:X))*y) (e12703 x y))
theorem e12733 [Identities X] [FlexibleAll X] (x y : X) : (b (L x y (b y (1:X))) ((1:X)*x)) = (a y (b y (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b j ((1:X)*x))) (e12732 y x))) (e5954 y (1:X) x))
theorem e12734 [Identities X] [FlexibleAll X] (x y : X) : (b (L x y (b y (1:X))) x) = (a y (b y (1:X)) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b (L x y (b y (1:X))) j)) (e8 x))) (e12733 x y))
theorem e12735 [Identities X] (x y z u : X) : (b x (y*(z*(T (b z (b y x)) u)))) = (K (b (y*z) x) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e357 y z x u))) (e2503 x (y*z) u))
theorem e12736 [Identities X] (x y z u : X) : (b x (y*(b z (T (z*(b y x)) u)))) = (K (b (y*(b z (1:X))) x) u) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (b x (y*j))) (e248 z (b y x) u))) (e12735 x y (b z (1:X)) u))
theorem e12737 [Identities X] (x y z : X) : (K (b ((x*y)*(b y (1:X))) x) z) = (b x ((x*y)*(b y (y*(b (x*y) x))))) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x ((x*y)*(b y j)))) (e4669 y x z))) (e12736 x (x*y) y z)))
theorem e12738 [Identities X] (x y z : X) : (K (b ((x*y)*(b y (1:X))) x) z) = (b x ((x*y)*(b (x*y) x))) :=
  (Eq.trans (e12737 x y z) (congrArg (fun j : X => (b x ((x*y)*j))) (e9 y (b (x*y) x))))
theorem e12739 [Identities X] (x y z : X) : (K (b ((x*y)*(b y (1:X))) x) z) = (1:X) :=
  (Eq.symm (e12439 (1:X) (b x ((x*y)*(b (x*y) x))) (K (b ((x*y)*(b y (1:X))) x) z) (Eq.symm (e34 x (x*y))) (e12738 x y z)))
theorem e12740 [Identities X] [FlexibleAll X] (x y z : X) : (K (b (L x y (b y (1:X))) x) z) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K (b j x) z)) (e12698 x y))) (e12739 x y z))
theorem e12741 [Identities X] [FlexibleAll X] (x y z : X) : (K (a x (b x (1:X)) y) z) = (1:X) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (K j z)) (e12734 y x))) (e12740 y x z))
theorem e12742 [Identities X] [FlexibleAll X] (x y z : X) : (T (a x (b x (1:X)) y) z) = (a x (b x (1:X)) y) :=
  (e627 (a x (b x (1:X)) y) z (e12741 x y z))
theorem e12743 (x y z : X) : (s x (T y (b y x))) = z → (b y x) = z :=
  fun h1 => (e12677 x (b y x) z (Eq.trans (congrArg (fun j : X => (s x j)) (Eq.symm (e145 y x))) h1))
theorem e12744 [Identities X] [FlexibleAll X] (x y z u : X) : (s x (a y (b y (1:X)) z)) = u → (b (a y (b y (1:X)) z) x) = u :=
  fun h1 => (e12743 x (a y (b y (1:X)) z) u (Eq.trans (congrArg (fun j : X => (s x j)) (e12742 y z (b (a y (b y (1:X)) z) x))) h1))
theorem e12745 (x y z : X) : (T x y) = (b y z) → (x*y) = z :=
  fun h1 => (e12576 y (x*y) z (Eq.trans (Eq.symm (e13 x y)) h1))
theorem e12746 [Identities X] [FlexibleAll X] (x y : X) : (T (s x y) x) = (b y x) :=
  (Eq.symm (e12526 (b y x) (T (s x y) (b (s x y) x)) (T (s x y) x) (Eq.symm (e146 x y)) (e12459 (s x y) x)))
theorem e12747 [FlexibleAll X] (x y : X) : (T (b x y) x) = (b x (T y x)) :=
  (Eq.trans (e13 (b x y) x) (congrArg (fun j : X => (b x j)) (Eq.symm (e12473 y x))))
theorem e12748 [Identities X] [FlexibleAll X] (x y : X) : (T (b x (s x y)) x) = (b x (b y x)) :=
  (Eq.trans (e12747 x (s x y)) (congrArg (fun j : X => (b x j)) (e12746 x y)))
theorem e12749 [Identities X] [FlexibleAll X] (x y : X) : (T (L (b x (1:X)) x y) y) = (b y (b x y)) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (T j y)) (Eq.symm (e12728 x y)))) (e12748 y x))
theorem e12750 [Identities X] [FlexibleAll X] (x y : X) : ((L (b x (1:X)) x y)*y) = (b x y) :=
  (e12745 (L (b x (1:X)) x y) y (b x y) (e12749 x y))
theorem e12751 [Identities X] [FlexibleAll X] (x y : X) : ((L x (b x (1:X)) y)*y) = (b (b x (1:X)) y) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => ((L j (b x (1:X)) y)*y)) (e12437 x))) (e12750 (b x (1:X)) y))
theorem e12752 [Identities X] [FlexibleAll X] (x y : X) : ((L x (b x (1:X)) y)*(b x y)) = (b x (b (b x (1:X)) y)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (b x j)) (e12751 x y))) (e7468 x (b x (1:X)) y y)))
theorem e12753 [Identities X] (x y z : X) : (L (b (T x y) z) x y) = (b (x*y) (y*z)) :=
  (Eq.symm (e12526 (b (x*y) (y*z)) (L (b (T x y) z) (T x y) y) (L (b (T x y) z) x y) (Eq.symm (e493 x y z)) (e6362 (b (T x y) z) x y)))
theorem e12754 (x y z : X) : x = y → (b x z) = (b y z) :=
  congrArg (fun j : X => b j z)
theorem e12755 (x y z : X) : (b (s (x*y) y) z) = (b x z) :=
  (e12754 (s (x*y) y) x z (e15 x y))
theorem e12756 [Identities X] [FlexibleAll X] (x y : X) : (s x (T y x)) = (b y x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e12459 y x))) (e451 x y))
theorem e12757 [Identities X] [FlexibleAll X] (x y : X) : (s x (b x y)) = (b (s y x) x) :=
  (Eq.trans (Eq.symm (congrArg (fun j : X => (s x j)) (e43 y x))) (e12756 x (s y x)))
theorem e12758 (x y z : X) : (b x (y*(1:X))) = z → (b x y) = z :=
  fun h1 => (e12442 x (b x y) z (Eq.trans (congrArg (fun j : X => (b x j)) (e35 x y)) h1))
theorem e12759 (x y z : X) : (L (b x (1:X)) x y) = z → (b (y*x) y) = z :=
  fun h1 => (e12758 (y*x) y z (Eq.trans (Eq.symm (e209 x (1:X) y)) h1))
theorem e12760 [Identities X] [FlexibleAll X] (x y : X) : (b (x*y) x) = (b x (s x y)) :=
  (e12759 y x (b x (s x y)) (e12728 y x))
theorem e12761 [Identities X] [FlexibleAll X] (x y : X) : (x*(b (x*y) x)) = (s x y) :=
  (e12642 x (s x y) (b (x*y) x) (Eq.symm (e12760 x y)))
theorem e12762 [Identities X] [FlexibleAll X] (x y : X) : (s x (b x y)) = (x*(b y x)) :=
  (Eq.symm (Eq.trans (Eq.symm (congrArg (fun j : X => (x*(b j x))) (e3 x y))) (e12761 x (b x y))))
theorem e12763 [Identities X] [FlexibleAll X] (x y : X) : (b (s x y) y) = (y*(b x y)) :=
  (e12526 (b (s x y) y) (s y (b y x)) (y*(b x y)) (Eq.symm (e12757 y x)) (e12762 y x))

end AimBound.Cert
