import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Cosets

/- Splicing a two-component direction into a Hamilton circuit. All uses
supply the connectivity test for the two retained portions of the circuit. -/
namespace SixBridge
noncomputable section
open Equiv CaySq AddSubgroup
variable {V : Type} [AddCommGroup V] [Fintype V] {S : Finset V}
    {a b c d x y z : V} {g l : Net V}

lemma walk_interval {α : Type} {i j : ℕ} (f : ℕ → α) (ij : i ≤ j)
    (step : ∀ k, i ≤ k → k < j → f k = f (k+1)) : f i = f j := by
  induction j,ij using Nat.le_induction with
  | base => rfl
  | succ k h ih => exact (ih (fun t ht he => step t ht (by omega))).trans (step k h (by omega))

lemma pin_line (a x : V) (F : V → ℤ)
    (h : ∀ w, w-x ∈ zmultiples a → w ≠ x → F w = F (w+a))
    (y : V) (hy : y-x ∈ zmultiples a) : F y = F x := by
  by_cases e : y = x
  · rw [e]
  let f (i : ℕ) := F (x+i • a)
  have lo := pos_ne hy (sub_ne_zero.mpr e)
  have w := walk_interval f (pos_lt a (y-x)).le (by
    intro i hi hi'
    have ne : x+i • a ≠ x := by
      intro he
      have t : i • a = 0 := by simpa using he
      have b := pos_of hi'
      rw [t,pos_zero] at b
      omega
    change F (x+i • a) = F (x+(i+1) • a)
    rw [succ_nsmul,← add_assoc]
    exact h _ (by simpa using nsmul_mem (mem_zmultiples a) i) ne)
  simpa [f,pos_spec hy,addOrderOf_nsmul_eq_zero] using w

omit [Fintype V] in
lemma undirected (d : V) (hd : d ≠ -d) (x y : V)
    (e : s(x,x+d) = s(y,y+d)) : x = y := by
  rcases Sym2.eq_iff.mp e with ⟨eq,_⟩|⟨ex,ey⟩
  · exact eq
  rw [ex,add_assoc] at ey
  exact (hd (eq_neg_iff_add_eq_zero.mpr
    (add_left_cancel (ey.trans (add_zero y).symm)))).elim

omit [Fintype V] in
lemma parallel_ne (a d x : V) (ha : a ≠ 0) (hd : d ≠ -d) :
    s(x,x+d) ≠ s(x+a,x+a+d) := by
  intro e
  have he := undirected _ hd _ _ e
  exact ha (add_left_cancel (he.symm.trans (add_zero x).symm))

omit [Fintype V] in
lemma mixed_ne (H : HamTorus.Directions a d) (x y : V) :
    s(x,x+a) ≠ s(y,y+d) := by
  intro e
  rcases Sym2.eq_iff.mp e with ⟨rfl,eq⟩|⟨ex,ey⟩
  · exact H.ab (add_left_cancel eq)
  rw [ex,add_assoc] at ey
  have s : d+a=0 := add_left_cancel (ey.trans (add_zero _).symm)
  exact H.flip.anb (eq_neg_iff_add_eq_zero.mpr s)

lemma arrow (a x : V) : 0 < strand a x (x+a) := by
  rw [strand_circle,circle_pos]; exact .inl rfl

def rect (x d a : V) (_ : Unit) : Box V := ⟨x,x+d,x+a,x+a+d⟩

def Off (g : Net V) (x d a : V) (F : V → ℤ) :=
  ∀ u v, 0 < g u v → s(u,v) ≠ s(x,x+d) → s(u,v) ≠ s(x+a,x+a+d) → F u = F v

def Coherent (g : Net V) (x d a : V) :=
  ∀ F, Off g x d a F → F x = F (x+a) → F (x+d) = F (x+a+d) → F x = F (x+d)

lemma rect_ok (H : HamTorus.Directions a d) (first : 0 < g x (x+d))
    (last : 0 < g (x+a) (x+a+d)) : Legal g (rect x d a) := by
  have ne (z : V) : z ≠ z+d := fun e => H.b0 (add_left_cancel (e.symm.trans (add_zero z).symm))
  have diff := parallel_ne _ _ x H.a0 H.b2
  refine ⟨?_,?_,?_⟩
  · rintro _ (_|_) <;> exact ne _
  · rintro _ (_|_)
    · exact first
    · exact last
  · rintro ⟨⟩ (_|_) ⟨⟩ (_|_) e
    · exact ⟨rfl,rfl⟩
    · exact (diff e).elim
    · exact (diff e.symm).elim
    · exact ⟨rfl,rfl⟩

lemma merge (H : HamTorus.Directions a d) (ha : Half a) (hd : d ∉ zmultiples a) (x : V) :
    Round (patch (strand a) (rect x a d)) := by
  apply Legal.round (strand_reg a) (rect_ok H.flip (arrow _ _) (arrow _ _))
  intro F keep first _
  have e : F x = F (x+d) := first ()
  have next (w) (l : w ≠ x) (r : w ≠ x+d) : F w = F (w+a) := by
    apply keep _ _ (arrow _ _)
    rintro _ (_|_) eq
    · exact l (undirected _ H.a2 _ _ eq)
    · exact r (undirected _ H.a2 _ _ eq)
  have all (y) : F y = F x := by
    rcases ha.classify hd (y-x) with h|h
    · refine pin_line a x F ?_ y h
      intro w hw wne
      apply next _ wne
      rintro rfl
      exact hd (by simpa using hw)
    · rw [sub_sub] at h
      refine (pin_line a (x+d) F ?_ y h).trans e.symm
      intro w hw wne
      apply next _ _ wne
      rintro rfl
      have n : -d ∈ zmultiples a := by simpa using hw
      exact hd (by simpa using neg_mem n)
  exact fun u v => (all u).trans (all v).symm

lemma coherent_round (H : HamTorus.Directions a d) (hg : Round g)
    (first : 0 < g x (x+d)) (last : 0 < g (x+a) (x+a+d)) (coh : Coherent g x d a) :
    Round (patch g (rect x d a)) := by
  apply Legal.round ⟨hg.nn,hg.sym,hg.two⟩ (rect_ok H first last)
  intro F keep u v
  have off : Off g x d a F := by
    intro y z e ny nz
    exact keep _ _ e (fun _ j => by cases j;exact ny;exact nz)
  have f := coh F off (u ()) (v ())
  apply hg.mono F
  intro y z h
  by_cases e : s(y,z) = s(x,x+d)
  · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact f
    · exact f.symm
  by_cases e' : s(y,z) = s(x+a,x+a+d)
  · have f' : F (x+a) = F (x+a+d) := (u ()).symm.trans (f.trans (v ()))
    rcases Sym2.eq_iff.mp e' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact f'
    · exact f'.symm
  exact off _ _ h e e'

lemma splice (D : Triple S a b c) (ha : Half a) (H : HamTorus.Directions a d)
    (hd : d ∉ zmultiples a) (hg : Round g) (hl : Round l)
    (cover : strand b + strand c = g + l)
    (first : 0 < g x (x+d)) (last : 0 < g (x+a) (x+a+d)) (coh : Coherent g x d a) :
    Goal S := by
  classical
  apply complete (coherent_round H hg first last coh) (merge H ha hd x) hl
  have e : rect x a d = fun i => (rect x d a i).flip := by
    funext i
    simp only [rect,Box.flip,show x+d+a=x+a+d by abel]
  rw [e,patch_balance,D.rotate.sum,cover]
  abel

end
end SixBridge
