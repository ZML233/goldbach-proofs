import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarCycle
import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarSlots
import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarEqual

/- Complete the two-star comparison. At the first end, the two lost
   extensions have one additional leaf. Their common leading term reads
   the extended bags even when a new terminal starts at that degree. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

open FourHub.Marked

lemma Cycle.visible (s : Cycle g h k x y) (_a : g<h) (_b : h<k)
    (v : j ≤ 1+x.b.sum+h) :
    Visible (dat g h k x) j ∧ Visible (dat g h k y) j := by
  unfold Cycle cyclic at s
  simp only [Visible,dat,true_implies]
  omega

lemma Cycle.small (s : Cycle g h k x y) (t : Uniform G H g h k d x y) :
    x.b=y.c := by
  have p := t.twins
  obtain ⟨a,b,c⟩ := p.left.pos
  obtain ⟨z,w⟩ := s.visible t.gh t.hk (j:=1+x.b.sum) (by omega)
  obtain ⟨i,j,q,r,f,e,m⟩ := s
  have hd := t.three
  have yb := p.left.good.2.1
  have yz := p.right.good.2.2.1
  have hi : 2 ≤ 1+x.b.sum := by
    have := sum_large yb
    have := t.left.2.1
    omega
  apply recover yb yz (by rw [t.left.2.1]; omega) p.right.size.2.2 f.symm
  intro R _ _ v
  have u := p.compare v hi z w
    (current yb yz b c hi rfl (by omega))
    (future p.left.good.2.2.1 p.right.good.1 c a hi (by omega) (by omega))
    (future p.left.good.1 p.right.good.2.1 a b hi (by omega) (by omega))
  simpa [sub_eq_zero] using u

lemma Cycle.middle (s : Cycle g h k x y) (t : Uniform G H g h k d x y) :
    x.c=y.a := by
  have p := t.twins
  have M := s.small t
  obtain ⟨a,b,c⟩ := p.left.pos
  have e : 1+x.c.sum < 1+x.b.sum+h := by unfold Cycle cyclic at s; omega
  obtain ⟨z,w⟩ := s.visible t.gh t.hk e.le
  obtain ⟨i,j,q,r,f,_,_⟩ := s
  have hd := t.three
  have xb := p.left.good.2.2.1
  have ya := p.right.good.1
  have hi : 2 ≤ 1+x.c.sum := by
    have := sum_large xb
    have := t.left.2.2
    omega
  apply recover xb ya (by rw [t.left.2.2]; omega) p.right.size.1 q.symm
  intro R _ _ v
  have a1 : Slot v (1+x.c.sum) x.b h y.c k 0 := by
    rw [← M]
    exact existing_zero x.b b t.hk hi e
  have u := p.compare v hi z w a1
    (current xb ya c a hi rfl (by omega))
    (future p.left.good.1 p.right.good.2.1 a b hi (by omega) (by omega))
  simpa [sub_eq_zero] using u

lemma Cycle.last (s : Cycle g h k x y) (t : Uniform G H g h k d x y) :
    x.b.sum+h ≤ x.a.sum := by
  by_contra! e
  have p := t.twins
  have M := s.small t
  have N := s.middle t
  obtain ⟨a,b,c⟩ := p.left.pos
  obtain ⟨z,w⟩ := s.visible t.gh t.hk (j:=1+x.a.sum) (by omega)
  obtain ⟨i,j,q,r,f,ma,_⟩ := s
  have hd := t.three
  have xa := p.left.good.1
  have yb := p.right.good.2.1
  have hi : 2 ≤ 1+x.a.sum := by omega
  have V : x.a=y.b := by
    apply recover xa yb (by rw [t.left.1]; omega) p.right.size.2.1 r.symm
    intro R _ _ v
    have a1 : Slot v (1+x.a.sum) x.b h y.c k 0 := by
      rw [← M]
      exact existing_zero x.b b t.hk hi (by omega)
    have a2 : Slot v (1+x.a.sum) x.c k y.a g 0 := by
      rw [← N]
      exact slot_before v x.c a (t.gh.trans t.hk) hi (by omega)
    have u := p.compare v hi z w a1 a2 (current xa yb a b hi rfl (by omega))
    simpa [sub_eq_zero] using u
  apply t.distinct
  apply add_left_cancel (a:=x.a+x.b+x.c)
  calc
    _ = total x := by unfold total; ac_rfl
    _ = total y := p.arms
    _ = _ := by rw [M,N,V]; unfold total; ac_rfl

lemma cons_good (p : 0 < g) (h : TwigTree.good A) : TwigTree.good (g ::ₘ A) := by
  intro i hi
  rcases Multiset.mem_cons.mp hi with rfl|k
  · exact p
  exact h i k

lemma Cycle.at_end (s : Cycle g h k x y) (t : Uniform G H g h k d x y) :
    h ::ₘ x.b = g ::ₘ x.c := by
  have p := t.twins
  have M := s.small t
  have N := s.middle t
  have e := s.last t
  obtain ⟨a,b,c⟩ := p.left.pos
  obtain ⟨z,w⟩ := s.visible t.gh t.hk (j:=1+(x.b.sum+h)) (by omega)
  obtain ⟨i,j,q,r,f,ma,_⟩ := s
  have hd := t.three
  have hi : 2 ≤ 1+(x.b.sum+h) := by
    have v := sum_large p.left.good.2.1
    have := t.left.2.1
    omega
  have a1 : Slot test (1+(x.b.sum+h)) x.b h y.c k (-blockWeight test (h ::ₘ x.b)) := by
    rw [← M]
    have v := existing test x.b b t.hk hi (by omega)
    rw [ite_eq_left (by omega)] at v
    exact v.flip (by omega)
  have a2 : Slot test (1+(x.b.sum+h)) x.c k y.a g (blockWeight test (g ::ₘ x.c)) := by
    rw [← N]
    have v := existing test x.c a (t.gh.trans t.hk) hi (by omega)
    rw [ite_eq_left (by omega)] at v
    exact v
  have u := p.compare test hi z w a1 a2
    (newly test p.left.good.1 p.right.good.2.1 a b hi (by omega) (by omega))
  exact collision (cons_good b p.left.good.2.1) (cons_good a p.left.good.2.2.1)
    p.left.good.1 p.right.good.2.1
    (by rw [Multiset.card_cons,t.left.2.1]) (by rw [Multiset.card_cons,t.left.2.2])
    t.left.1 t.right.2.1 (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.sum_cons]; omega)
    (by omega) u

lemma extension_jump (a : TwigTree.good A) (b : TwigTree.good B)
    (p : g < h) (w : h ::ₘ A = g ::ₘ B) :
    First (diff0 B A) g 1 := by
  have q := congrArg (decay u0) w
  simp only [decay,Multiset.map_cons,Multiset.prod_cons] at q
  have e : diff0 B A = u0^g * decay u0 B - u0^h * decay u0 A := by
    unfold diff0 decay
    linear_combination -q
  rw [e,sub_eq_add_neg]
  have s := (First.monomial g).right (decay_at b)
  have t := (First.monomial h).right (decay_at a)
  simpa using s.sum_left t.neg (by omega)

theorem Cycle.impossible (s : Cycle g h k x y) (t : Uniform G H g h k d x y) : False := by
  have e := extension_jump t.twins.left.good.2.1 t.twins.left.good.2.2.1 t.gh (s.at_end t)
  rw [s.small t] at e
  obtain ⟨z,u,hz,hu,_,_,w⟩ := t.jumps.witness
  have q := (w.eq_of_ne e hu one_ne_zero).1
  have v := s.last t
  have a := t.gh
  unfold Cycle cyclic at s
  omega

theorem distinct (p : Match G H g h k x y) (a : g<h) (b : h<k) :
    Nonempty (G ≃g H) := by
  by_cases e : x=y
  · exact p.iso e
  obtain ⟨d,m⟩ := p.band e
  have t := uniform p m a b
  rcases t.cycle with w|w
  · exact (w.impossible t).elim
  exact (w.impossible t.swap).elim

theorem iso {A B C D E O F J : Multiset ℕ} {s t r : ℕ}
    (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : StarForm G A B C D g k h) (b : StarForm H E O F J s t r) : Nonempty (G ≃g H) := by
  obtain ⟨g,h,k,x,u,q⟩ := order ht (show Has G g k h ⟨A,C,D,B⟩ from a)
  obtain ⟨y,v⟩ := align ht hu hs u (show Has H s t r ⟨E,F,J,O⟩ from b)
  obtain ⟨z,w,f⟩ := arrange hu v x
  have p : Match G H g h k x z := ⟨ht,hu,hs,u,w,f⟩
  rcases q with eq|⟨l,m⟩
  · subst h
    exact repeated p
  exact distinct p l m

end StarCompare
