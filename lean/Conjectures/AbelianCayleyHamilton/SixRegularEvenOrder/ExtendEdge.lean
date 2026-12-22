import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.OddLayout

/- An edge of one colour is extended using the other colour. Even after
a fifth label has been forbidden, a suitable extension exists. -/
namespace SixBridge.Layers
open Equiv Finset
variable {X : Type} [Fintype X] {p q T : Perm X} {a b c d : X} {m : ℕ}

def Adj (p : Perm X) (a b : X) := p a = b ∨ p b = a

omit [Fintype X] in
lemma Adj.symm (h : Adj p a b) : Adj p b a := Or.symm h

def Apart (p q : Perm X) := ∀ x y, Adj p x y → ¬Adj q x y

omit [Fintype X] in
lemma Apart.symm (h : Apart p q) : Apart q p := fun x y a b => h x y b a

lemma no_closed (hp : p.IsCycleOn Set.univ) (x : X) (s : Finset X) (hx : x ∈ s)
    (lt : s.card < Fintype.card X) (h : ∀ u ∈ s, p u ∈ s) : False := by
  have sub : (univ : Finset X) ⊆ s := by
    intro u _
    obtain ⟨i,rfl⟩ := hp.exists_pow_eq' Set.finite_univ (Set.mem_univ x) (Set.mem_univ u)
    induction i with
    | zero => simpa
    | succ i ih => rw [pow_succ',Perm.mul_apply]; exact h _ (ih (mem_univ _))
  have := card_le_card sub
  rw [card_univ] at this
  omega

def DisjointEdges (a b c d : X) : Prop :=
  a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

omit [Fintype X] in
lemma DisjointEdges.symm (h : DisjointEdges a b c d) : DisjointEdges c d a b := by
  unfold DisjointEdges at *
  grind

set_option maxHeartbeats 800000 in
lemma outside_aux (hp : p.IsCycleOn Set.univ) (h : 6 ≤ Fintype.card X)
    (dis : DisjointEdges a b c d) (e : p a = b) (f : ¬Adj p c d) (z : X) :
    ∃ x y, (x=c ∨ x=d) ∧ Adj p x y ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d ∧ y ≠ z := by
  classical
  obtain ⟨ab,cd,ac,ad,bc,bd⟩ := dis
  have n := no_fixed hp (by omega)
  by_contra! bad
  have out (u) (hu : u=c ∨ u=d) : p u = a ∨ p u = z := by
    by_cases a' : p u = a
    · exact .inl a'
    right
    refine bad u (p u) hu (.inl rfl) a' ?_ ?_ ?_
    · intro eq
      have := p.injective (eq.trans e.symm)
      grind
    · rcases hu with rfl|rfl
      · exact n _
      · exact fun eq => f (.inr eq)
    · rcases hu with rfl|rfl
      · exact fun eq => f (.inl eq)
      · exact n _
  have back (u) (hu : u=c ∨ u=d) : p.symm u = b ∨ p.symm u = z := by
    have t : p (p.symm u) = u := p.apply_symm_apply _
    by_cases b' : p.symm u = b
    · exact .inl b'
    right
    refine bad u (p.symm u) hu (.inr t) ?_ b' ?_ ?_
    · intro eq; rw [eq,e] at t; grind
    · intro eq; rw [eq] at t; rcases hu with rfl|rfl
      · exact n _ t
      · exact f (.inl t)
    · intro eq; rw [eq] at t; rcases hu with rfl|rfl
      · exact f (.inr t)
      · exact n _ t
  have bc' := back c (.inl rfl)
  have bd' := back d (.inr rfl)
  have neq := p.symm.injective.ne cd
  have pb : p b = c ∨ p b = d := by
    rw [← p.eq_symm_apply,← p.eq_symm_apply]; grind
  have pz : p z = c ∨ p z = d := by
    rw [← p.eq_symm_apply,← p.eq_symm_apply]; grind
  apply no_closed hp a {a,b,c,d,z} (by simp)
  · have bound := Finset.card_insert_le a ({b,c,d,z} : Finset X)
    have := Finset.card_insert_le b ({c,d,z} : Finset X)
    have := Finset.card_insert_le c ({d,z} : Finset X)
    have := Finset.card_insert_le d ({z} : Finset X)
    rw [card_singleton] at this
    omega
  · have pc := out c (.inl rfl)
    have pd := out d (.inr rfl)
    intro u hu
    simp only [mem_insert,mem_singleton] at hu ⊢
    grind

lemma outside_edge (hp : p.IsCycleOn Set.univ) (h : 6 ≤ Fintype.card X)
    (dis : DisjointEdges a b c d) (e : Adj p a b) (f : ¬Adj p c d) (z : X) :
    ∃ x y, (x=c ∨ x=d) ∧ Adj p x y ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d ∧ y ≠ z := by
  rcases e with e|e
  · exact outside_aux hp h dis e f z
  · obtain ⟨x,y,hx,hy,yb,ya,rest⟩ := outside_aux hp h
      (a:=b) (b:=a) (by unfold DisjointEdges at *; grind) e f z
    exact ⟨x,y,hx,hy,ya,yb,rest⟩

def Ends (R : Rail X) (a b : X) := R.x = a ∧ R.u = b ∨ R.x = b ∧ R.u = a

omit [Fintype X] in
lemma new_rail (a b x y : X) (ab : a ≠ b) (hx : x=a ∨ x=b) (hy : Adj p x y)
    (ya : y ≠ a) (yb : y ≠ b) :
    ∃ R : Rail X, Ends R a b ∧ Adj p R.x R.v ∧ R.v = y := by
  rcases hx with rfl|rfl
  · exact ⟨⟨x,b,y,ab,ya.symm,yb.symm⟩,.inl ⟨rfl,rfl⟩,hy,rfl⟩
  · exact ⟨⟨x,a,y,ab.symm,yb.symm,ya.symm⟩,.inr ⟨rfl,rfl⟩,hy,rfl⟩

lemma extend (hp : p.IsCycleOn Set.univ) (hq : q.IsCycleOn Set.univ)
    (h : 6 ≤ Fintype.card X) (sep : Apart p q) (dis : DisjointEdges a b c d)
    (e : Adj p a b) (f : Adj q c d) :
    ∃ R S : Rail X, Ends R a b ∧ Ends S c d ∧ Adj q R.x R.v ∧ Adj p S.x S.v ∧ R.far S := by
  obtain ⟨x,y,hx,hy,yc,yd,ya,yb,_⟩ := outside_edge hq h dis.symm f (sep _ _ e) a
  obtain ⟨z,w,hz,hw,wa,wb,wc,wd,wy⟩ := outside_edge hp h dis e (sep.symm _ _ f) y
  obtain ⟨R,hr,pr,rv⟩ := new_rail _ _ _ _ dis.1 hx hy ya yb
  obtain ⟨S,hs,ps,sv⟩ := new_rail _ _ _ _ dis.2.1 hz hw wc wd
  refine ⟨R,S,hr,hs,pr,ps,?_⟩
  unfold Ends at hr hs
  unfold DisjointEdges at dis
  unfold Rail.far Rail.hit
  grind

end SixBridge.Layers
