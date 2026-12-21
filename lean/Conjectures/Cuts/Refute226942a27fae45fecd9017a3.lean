import Mathlib
import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Argument

/-!
# Loops with abelian inner mappings have central nilpotency class at most three

We establish the stronger bound without assuming nilpotence in advance.
The first central quotient is universally flexible and its commutators
commute with all elements. They lie in the left nucleus by the equational
lemmas, and in the right nucleus by passage to the opposite loop. Thus
the second central quotient, and every principal isotope of it, commute.
That forces associativity and gives the required three-step series.

The loop conventions and equational derivations follow R. Veroff's AIM
Project at https://www.cs.unm.edu/~veroff/AIM_REDONE/ and the background
notes by M. Kinyon at https://mysite.du.edu/~mkinyon/AIM/NIL3/ .
The Eq modules reconstruct eight Prover9 goals from nil3_2K.pf,
aa_instances_4.pf, a_instances.pf, uflex_to_mbol.pf and mbol_KK_to_aK1.pf
as explicit equalities. The Argument module combines them with the
center, quotient and isotope constructions. All three nucleus conditions
are retained in Central.
-/

theorem Conjectures.Cuts.Refute226942a27fae45fecd9017a3 : ¬ (by
  classical
  exact
    let L := fun (A : Type) [Mul A] [One A] => (∀ x : A, 1*x=x) ∧ (∀ x : A, x*1=x) ∧ (∀ a : A, Function.Bijective (a * ·)) ∧ (∀ a : A, Function.Bijective (· * a))
    let B := ∀ (A : Type) [Mul A] [One A], Prop
    let Z : ℕ → B := Nat.rec (motive := fun _ => B)
      (fun A _ _ => L A ∧ Subsingleton A)
      (fun _ F A _ _ => L A ∧ ∃ (D : Type) (_ : Mul D) (_ : One D) (f : A →ₙ* D),
        Function.Surjective f ∧ (∀ z : A, f z = 1 → (∀ x : A, z*x=x*z) ∧ ∀ x y : A, z*(x*y)=(z*x)*y ∧ x*(z*y)=(x*z)*y ∧ x*(y*z)=(x*y)*z) ∧ F D)
     ∃ (Q : Type) (_ : Mul Q) (_ : One Q) (h : L Q),
     let I := Subgroup.closure (Set.range (fun a : Q => Equiv.ofBijective (a * ·) (h.2.2.1 a)) ∪ Set.range (fun a : Q => Equiv.ofBijective (· * a) (h.2.2.2 a))) ⊓ MulAction.stabilizer (Equiv.Perm Q) (1 : Q)
     (∀ s t : I, s*t=t*s) ∧ (∃ c : ℕ, Z c Q) ∧ ¬ Z 3 Q) := by
  rintro ⟨Q, m, o, h, rest⟩
  let _ : AimBound.Laws Q := ⟨h⟩
  have ha : AimBound.AbelianInn Q := rest.1
  exact rest.2.2 (AimBound.classThree ha)
