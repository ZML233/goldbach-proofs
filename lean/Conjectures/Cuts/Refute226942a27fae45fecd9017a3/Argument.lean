import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Isotopy
import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Eq041

/-!
In any two successive quotients by the center, the second quotient is
commutative, and so are all its principal isotopes. The latter fact yields
associativity. The intermediate statements use maps collapsing central
orbits, since such maps transport directly to principal isotopes.
-/
noncomputable section
namespace AimBound
variable {A B C : Type} [Mul A] [One A] [Laws A] [Mul B] [One B] [Laws B]
  [Mul C] [One C] [Laws C]

theorem flipK {x y : A} (e : K x y = 1) : K y x = 1 := by
  rw [K,keq e,bSelf]

theorem centralK [Identities A] (x y z : A) : Central (K x (K y z)) :=
  centerBy _ (fun w => flipK (Cert.e10811 w x y z))
    (Cert.e12421 x y z) (fun t u => Cert.e12420 t u x y z)

theorem centralFlex [Identities A] (x y : A) : Central (a x y x) :=
  centerBy _ (Cert.e12424 x y) (Cert.e12422 x y) (fun t u => Cert.e12423 t u x y)

variable (F : Cover A B)

include F in
theorem afterK (ha : AbelianInn A) : Twice B := by
  let _ := identitiesOfAbelian ha
  constructor
  intro x y z
  obtain ⟨p,rfl⟩ := F.onto x
  obtain ⟨q,rfl⟩ := F.onto y
  obtain ⟨r,rfl⟩ := F.onto z
  have h := F.kill (centralK r p q)
  rw [F.commutator,F.commutator] at h
  exact flipK h

include F in
theorem afterFlex (ha : AbelianInn A) (x y : B) : x*y*x = x*(y*x) := by
  let _ := identitiesOfAbelian ha
  obtain ⟨p,rfl⟩ := F.onto x
  obtain ⟨q,rfl⟩ := F.onto y
  have h := F.kill (centralFlex p q)
  rw [F.assoc] at h
  exact (aeq h).symm

include F in
theorem allFlex (ha : AbelianInn A) : FlexibleAll B := by
  constructor
  intro x y z u
  obtain ⟨p,rfl⟩ := F.onto z
  obtain ⟨q,rfl⟩ := F.onto y
  exact congrArg Twist.val (afterFlex (F.twist p q) (Twist.abelian p q ha) ⟨x⟩ ⟨u⟩)

include F in
theorem leftK (ha : AbelianInn A) (x y z u : B) : K x y * (z*u) = (K x y*z)*u := by
  let _ := identitiesOfAbelian ha
  let _ := F.down
  let _ := afterK F ha
  let _ := allFlex F ha
  exact aeq (Cert.e22452 x y z u)

/-- If commutators commute with all elements, reversing the multiplication
and reversing the arguments of the commutator cancel one another. -/
theorem opK [Twice B] (x y : B) : K (Reverse.mk y) (Reverse.mk x) = Reverse.mk (K x y) := by
  apply canL (x := (Reverse.mk x)*(Reverse.mk y))
  refine (mulB _ _).trans ?_
  apply (Reverse.forget B).injective
  change x*y = K x y * (y*x)
  rw [keq (Twice.rule x y (y*x))]
  exact (mulB _ _).symm

include F in
theorem comCentral (ha : AbelianInn A) (x y : B) : Central (K x y) := by
  let _ := afterK F ha
  apply centerBy _ (Twice.rule x y)
  · intro z u
    rw [a,leftK F ha x y z u,bSelf]
  · intro z u
    have e := leftK F.reverse (Reverse.abelian ha) (Reverse.mk y) (Reverse.mk x)
      (Reverse.mk u) (Reverse.mk z)
    rw [opK] at e
    have eq : (z*u)*K x y = z*(u*K x y) := congrArg Reverse.val e
    rw [a,eq,bSelf]

variable (G : Cover B C)

include F G in
theorem commute2 (ha : AbelianInn A) (x y : C) : x*y = y*x := by
  obtain ⟨p,rfl⟩ := G.onto x
  obtain ⟨q,rfl⟩ := G.onto y
  have h := G.kill (comCentral F ha p q)
  rw [G.commutator] at h
  exact keq h

include F G in
theorem associative2 (ha : AbelianInn A) (x y z : C) : x*(y*z) = (x*y)*z := by
  have interchange (u v w : C) : (u*v)*w = (u*w)*v := by
    obtain ⟨p,hp⟩ := G.onto u
    obtain ⟨q,hq⟩ := F.onto p
    have eq := congrArg Twist.val (commute2 (F.twist q 1) (G.twist (F.f q) (F.f 1))
      (Twist.abelian q 1 ha) ⟨u*v⟩ ⟨u*w⟩)
    change s (u*v) (G.f (F.f 1)) * b (G.f (F.f q)) (u*w) =
      s (u*w) (G.f (F.f 1)) * b (G.f (F.f q)) (u*v) at eq
    have sr (c : C) : s c 1 = c := (mulO _).symm.trans (mulS _ _)
    rwa [F.unit,G.unit,hq,hp,bMul,bMul,sr,sr] at eq
  rw [commute2 F G ha x (y*z),interchange y z x,commute2 F G ha y x]

theorem classThree (ha : AbelianInn A) : Series 3 A := by
  apply stepSeries
  apply stepSeries
  apply firstSeries
  let P := centerMap A
  let D := centerMap (CQ A)
  intro z
  exact ⟨commute2 P D ha z,fun x y => ⟨associative2 P D ha z x y,
    associative2 P D ha x z y,associative2 P D ha x y z⟩⟩

end AimBound
