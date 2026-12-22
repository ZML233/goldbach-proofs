import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.ExtendEdge

/- In cyclic order there are at most three places within one step of
the antipode. Thus one of the four incident edges leaves more than half
the vertices in one open arc. The other cycle has an edge inside it. -/
namespace SixBridge.Layers
open Equiv HamOdd
variable {X : Type} [Fintype X] {p q T : Perm X} {a b c d : X}

lemma distance (ht : T.IsCycleOn Set.univ) (ab : a ≠ b) :
    place T a b + place T b a = Fintype.card X := by
  have h := place_lt ht a b
  have ne := (place_injective ht a).ne ab
  rw [place_self ht] at ne
  have u : (T ^ (Fintype.card X - place T a b)) b = a := by
    have eq : (T ^ (Fintype.card X - place T a b)) ((T ^ place T a b) a) = a := by
      rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel h.le,pow_size ht]
    rwa [pow_place ht] at eq
  have e := place_pow ht b (n:=Fintype.card X - place T a b) (by omega)
  rw [u] at e
  omega

lemma other_ne (hp : p.IsCycleOn Set.univ) (h : 3 ≤ Fintype.card X) (x : X) :
    p x ≠ p.symm x := by
  intro e
  exact no_return hp h _ (p.eq_symm_apply.mp e)

lemma short (hp : p.IsCycleOn Set.univ) (hq : q.IsCycleOn Set.univ) (ht : T.IsCycleOn Set.univ)
    (h : 3 ≤ Fintype.card X) (sep : Apart p q) :
    ∃ a b, a ≠ b ∧ 2*(place T a b+1) < Fintype.card X ∧ (Adj p a b ∨ Adj q a b) := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  by_contra! fail
  have bounds (u) (a : Adj p x u ∨ Adj q x u) :
      Fintype.card X ≤ 2*(place T x u+1) ∧ 2*place T x u ≤ Fintype.card X + 2 := by
    have ne : x ≠ u := by
      rintro rfl
      rcases a with (e|e)|(e|e) <;> first | exact no_fixed hp h x e | exact no_fixed hq h x e
    have r : Adj p u x ∨ Adj q u x := a.imp Adj.symm Adj.symm
    have f : ¬ 2*(place T x u + 1) < Fintype.card X := by
      intro hl
      have bad := fail x u ne hl
      exact a.elim bad.1 bad.2
    have g : ¬ 2*(place T u x + 1) < Fintype.card X := by
      intro hl
      have bad := fail u x ne.symm hl
      exact r.elim bad.1 bad.2
    have d := distance ht ne
    omega
  have p1 : Adj p x (p x) := .inl rfl
  have p2 : Adj p x (p.symm x) := .inr (p.apply_symm_apply _)
  have q1 : Adj q x (q x) := .inl rfl
  have q2 : Adj q x (q.symm x) := .inr (q.apply_symm_apply _)
  have neq {u v} (a : Adj p x u) (b : Adj q x v) : place T x u ≠ place T x v :=
    (place_injective ht x).ne (fun e => sep _ _ a (e.symm ▸ b))
  have a := bounds _ (.inl p1)
  have b := bounds _ (.inl p2)
  have c := bounds _ (.inr q1)
  have d := bounds _ (.inr q2)
  have ab := (place_injective ht x).ne (other_ne hp h x)
  have cd := (place_injective ht x).ne (other_ne hq h x)
  have ac := neq p1 q1
  have bc := neq p2 q1
  have ad := neq p1 q2
  have bd := neq p2 q2
  omega

structure Ordered4 (T : Perm X) (a b c d : X) : Prop where
  ab : place T a a < place T a b
  bc : place T a b < place T a c
  cd : place T a c < place T a d

lemma Ordered4.disj (o : Ordered4 T a b c d) : DisjointEdges a b c d := by
  have ne {x y : X} (lt : place T a x < place T a y) : x ≠ y :=
    fun e => (Nat.ne_of_lt lt) (congrArg (place T a) e)
  exact ⟨ne o.ab,ne o.cd,ne (o.ab.trans o.bc),ne (o.ab.trans (o.bc.trans o.cd)),
    ne o.bc,ne (o.bc.trans o.cd)⟩

lemma long_arc (hq : q.IsCycleOn Set.univ) (ht : T.IsCycleOn Set.univ)
    (size : 3 ≤ Fintype.card X) (ab : a ≠ b)
    (h : 2 * (place T a b + 1) < Fintype.card X) :
    ∃ c d, Adj q c d ∧ Ordered4 T a b c d := by
  let k := place T a b + 1
  let f (i : Bool) := if i then q else (1 : Perm X)
  obtain ⟨x,hx⟩ := avoid f (fun j : Fin k => (T ^ j.val) a)
    (by rw [Fintype.card_bool,Fintype.card_fin];exact h)
  have late (i : Bool) : place T a b < place T a (f i x) := by
    by_contra! hl
    exact hx i ⟨place T a (f i x),Nat.lt_succ_of_le hl⟩ (pow_place ht _ _).symm
  have ab' : place T a a < place T a b := by
    have e := (place_injective ht a).ne ab
    rw [place_self ht] at e ⊢
    omega
  rcases ((place_injective ht a).ne (no_fixed hq size x)).lt_or_gt with e|e
  · exact ⟨q x,x,.inr rfl,ab',late true,e⟩
  · exact ⟨x,q x,.inl rfl,ab',late false,e⟩

end SixBridge.Layers
