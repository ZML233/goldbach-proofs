import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarOrder
import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarMinimum

/- Once the starts and ends are known, the only possible change of the
   least incident gaps has to be a three-cycle. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

def perm (a b c u v w : ℕ) :=
  (u=a ∧ v=b ∧ w=c) ∨ (u=a ∧ v=c ∧ w=b) ∨
  (u=b ∧ v=a ∧ w=c) ∨ (u=b ∧ v=c ∧ w=a) ∨
  (u=c ∧ v=a ∧ w=b) ∨ (u=c ∧ v=b ∧ w=a)

lemma count_to_perm {a b c u v w : ℕ} (e : ∀ z, count3 z a b c = count3 z u v w) :
    perm a b c u v w := by
  have eq : a ::ₘ b ::ₘ c ::ₘ (0:Multiset ℕ) = u ::ₘ v ::ₘ w ::ₘ 0 := by
    apply Multiset.ext.mpr
    intro z
    have p (x y t : ℕ) :
        ((x ::ₘ y ::ₘ t ::ₘ (0:Multiset ℕ)).count z : ℤ) = count3 z x y t := by
      simp [Multiset.count_cons,Multiset.count_singleton,count3,flag,eq_comm]
      ring
    have q := e z
    rw [← p,← p] at q
    exact_mod_cast q
  have two {a b u v : ℕ} (z : a ::ₘ b ::ₘ (0:Multiset ℕ) = u ::ₘ v ::ₘ 0) :
      (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by
    have p : u ∈ a ::ₘ b ::ₘ (0:Multiset ℕ) := by rw [z]; simp
    simp at p
    rcases p with z1|z2 <;> subst u
    · simp at z; omega
    rw [Multiset.cons_swap a b] at z
    simp at z
    omega
  have p : u ∈ a ::ₘ b ::ₘ c ::ₘ (0:Multiset ℕ) := by rw [eq]; simp
  simp at p
  unfold perm
  rcases p with z1|z2|z3 <;> subst u
  · rcases two ((Multiset.cons_inj_right _).mp eq) with z|z
    · exact Or.inl ⟨rfl,z⟩
    exact Or.inr (Or.inl ⟨rfl,z⟩)
  · rw [Multiset.cons_swap a b] at eq
    rcases two ((Multiset.cons_inj_right _).mp eq) with z|z
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,z⟩))
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,z⟩)))
  rw [Multiset.cons_swap b c,Multiset.cons_swap a c] at eq
  rcases two ((Multiset.cons_inj_right _).mp eq) with z|z
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,z⟩))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,z⟩))))

def cyclic (g h k a b c u v w : ℕ) :=
  b<c ∧ c<a ∧ u=c ∧ v=a ∧ w=b ∧ b+h=c+g ∧ c+k=a+h

set_option maxHeartbeats 850000 in
lemma cycle_arith {a b c u v w : ℕ}
    (s : perm (1+a) (1+b) (1+c) (1+u) (1+v) (1+w))
    (e : perm (1+a+g) (1+b+h) (1+c+k) (1+u+g) (1+v+h) (1+w+k))
    (gh : g<h) (hk : h<k)
    (ne : ¬(a=u ∧ b=v ∧ c=w)) :
    cyclic g h k a b c u v w ∨ cyclic g h k u v w a b c := by
  simp only [perm,Nat.add_left_cancel_iff] at s
  unfold perm at e
  rcases s with ⟨ua,vb,wc⟩|⟨ua,vc,wb⟩|⟨ub,va,wc⟩|⟨ub,vc,wa⟩|⟨uc,va,wb⟩|⟨uc,vb,wa⟩ <;>
    subst u <;> subst v <;> subst w
  · exact (ne ⟨rfl,rfl,rfl⟩).elim
  · exfalso; omega
  · exfalso; omega
  · right
    unfold cyclic
    omega
  · left
    unfold cyclic
    omega
  exfalso
  omega

def Cycle (g h k : ℕ) (x y : Row) :=
  cyclic g h k x.a.sum x.b.sum x.c.sum y.a.sum y.b.sum y.c.sum

lemma Uniform.cycle (t : Uniform G H g h k d x y) :
    Cycle g h k x y ∨ Cycle g h k y x := by
  obtain ⟨l,_,_,_,_,r⟩ := t.minimum
  have p := count_to_perm (fun z => (t.hist z).1)
  have q := count_to_perm (fun z => (t.hist z).2)
  apply cycle_arith p q t.gh t.hk
  rintro ⟨ha,hb,hc⟩
  exact r (by rw [ha,hb,hc]; simp)

end StarCompare
