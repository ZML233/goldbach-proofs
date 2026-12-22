import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Switching

namespace SixBridge
noncomputable section
open CaySq Finset Equiv
open AlspachSixReg
open scoped Classical
variable {X : Type} [Fintype X] {p : Perm X}

lemma close_gap {F : X → ℤ} (p : Perm X) (z : X)
    (h : ∀ x, x ≠ z → F x = F (p x)) : F z = F (p z) := by
  have e := Equiv.sum_comp p F
  rw [← sum_erase_add _ _ (mem_univ z),← sum_erase_add _ F (mem_univ z)] at e
  have c : ∑ x ∈ univ.erase z, F (p x) = ∑ x ∈ univ.erase z, F x :=
    sum_congr rfl (fun x hx => (h x (mem_erase.mp hx).1).symm)
  rw [c] at e
  exact (add_left_cancel e).symm

lemma cycle_far (hp : p.IsCycleOn Set.univ) (x : X) {i j : ℕ}
    (hi : i < Fintype.card X) (hj : j < Fintype.card X) (ne : i ≠ j) :
    (p ^ i) x ≠ (p ^ j) x := by
  have hc : p.IsCycleOn (↑(univ : Finset X) : Set X) := by simpa
  intro e
  apply ne
  exact hc.injOn_pow_apply (mem_univ x) (by rw [Set.mem_Iio,card_univ]; exact hi)
    (by rw [Set.mem_Iio,card_univ]; exact hj) e

lemma no_return (hp : p.IsCycleOn Set.univ) (h : 3 ≤ Fintype.card X) (x : X) :
    p (p x) ≠ x := by
  simpa [pow_two] using cycle_far hp x (i:=2) (j:=0) (by omega) (by omega) (by decide)

lemma no_fixed (hp : p.IsCycleOn Set.univ) (h : 3 ≤ Fintype.card X) (x : X) :
    p x ≠ x := by
  simpa using cycle_far hp x (i:=1) (j:=0) (by omega) (by omega) (by decide)

lemma circle_unique (hp : p.IsCycleOn Set.univ) (h : 3 ≤ Fintype.card X) {u v : X}
    (e : s(u,p u) = s(v,p v)) : u = v := by
  rcases Sym2.eq_iff.mp e with ⟨rfl,_⟩|⟨rfl,g⟩
  · rfl
  · exact (no_return hp h _ g).elim

lemma cycle_off (hp : p.IsCycleOn Set.univ) (h : 3 ≤ Fintype.card X) (F : X → ℤ)
    (a b : X) (off : ∀ x, s(x,p x) ≠ s(a,b) → F x = F (p x)) : ∀ x y, F x = F y := by
  apply fromCycle hp
  by_cases ex : ∃ z, s(z,p z) = s(a,b)
  · obtain ⟨z,hz⟩ := ex
    have keep (x) (ne : x ≠ z) : F x = F (p x) :=
      off x (fun e => ne (circle_unique hp h (e.trans hz.symm)))
    intro x
    by_cases e : x = z
    · rw [e]; exact close_gap p z keep
    exact keep _ e
  · exact fun x => off x (fun e => ex ⟨x,e⟩)

namespace Layers

structure Tie (X : Type) where
  u : X
  v : X

def Tie.code (e : Tie X) := s(e.u,e.v)
def Tie.fits (e : Tie X) (p : Perm X) := p e.u = e.v ∨ p e.v = e.u
def Tie.atEnd (e : Tie X) (j : Bool) := if j then e.v else e.u
def Tie.rev (e : Tie X) : Tie X := ⟨e.v,e.u⟩

omit [Fintype X] in
lemma Tie.rev_code (e : Tie X) : e.rev.code = e.code := Sym2.eq_swap

omit [Fintype X] in
lemma Tie.rev_fits {e : Tie X} (h : e.fits p) : e.rev.fits p := h.symm

lemma Tie.ne {e : Tie X} (he : e.fits p) (hp : p.IsCycleOn Set.univ)
    (h : 3 ≤ Fintype.card X) : e.u ≠ e.v := by
  intro eq
  rcases he with a|a
  · exact no_fixed hp h _ (a.trans eq.symm)
  · exact no_fixed hp h _ (a.trans eq)

variable {m : ℕ}
abbrev Board (m : ℕ) (X : Type) := Fin (m+1) × X
def lay (m : ℕ) (p : Perm X) : Perm (Board m X) := Equiv.prodCongr (Equiv.refl _) p
def sq (i : Fin m) (e : Tie X) : Box (Board m X) :=
  ⟨(i.castSucc,e.u),(i.castSucc,e.v),(i.succ,e.u),(i.succ,e.v)⟩
def level (i : Fin m) (j : Bool) : Fin (m+1) := if j then i.succ else i.castSucc

omit [Fintype X] in
lemma side_eq (i : Fin m) (e : Tie X) (j : Bool) :
    (sq i e).side j = s((level i j,e.u),(level i j,e.v)) := by cases j <;> rfl

omit [Fintype X] in
lemma side_match (i : Fin m) (e : Tie X) (j : Bool) {k : Fin (m+1)} {x y : X}
    (h : s((k,x),(k,y)) = (sq i e).side j) :
    k = level i j ∧ s(x,y) = e.code := by
  rw [side_eq, Sym2.eq_iff] at h
  simp only [Prod.mk.injEq] at h
  simp only [Tie.code,Sym2.eq_iff]
  tauto

structure Plan (m : ℕ) (p : Perm X) where
  tie : Fin m → Tie X
  fits : ∀ i, (tie i).fits p
  diff : ∀ i j, i.val+1 = j.val → (tie i).code ≠ (tie j).code

namespace Plan
variable (D : Plan m p)

def boxes (i : Fin m) := sq i (D.tie i)
def paint := patch (circle (lay m p)) D.boxes

lemma legal (hp : p.IsCycleOn Set.univ) (size : 3 ≤ Fintype.card X) :
    Legal (circle (lay m p)) D.boxes := by
  refine ⟨?_,?_,?_⟩
  · intro i j eq
    apply Tie.ne (D.fits i) hp size
    cases j <;> exact congrArg Prod.snd eq
  · intro i j
    rw [circle_pos]
    have h := D.fits i
    cases j <;> rcases h with e|e
    · exact Or.inl (Prod.ext rfl e)
    · exact Or.inr (Prod.ext rfl e)
    · exact Or.inl (Prod.ext rfl e)
    · exact Or.inr (Prod.ext rfl e)
  · intro i j k l e
    unfold boxes at e
    rw [side_eq i] at e
    obtain ⟨hl,hc⟩ := side_match _ _ _ e
    change (D.tie i).code = (D.tie k).code at hc
    have a := congrArg Fin.val hl
    cases j <;> cases l <;> simp [level] at a
    · exact ⟨Fin.ext a,rfl⟩
    · exact (D.diff k i a.symm hc.symm).elim
    · exact (D.diff i k a hc).elim
    · exact ⟨Fin.ext a,rfl⟩

lemma connected (hp : p.IsCycleOn Set.univ) (size : 3 ≤ Fintype.card X) : Round D.paint := by
  apply Legal.round (regular _) (D.legal hp size)
  intro F keep left right
  have row_const (k : Fin (m+1)) : ∀ x y, F (k,x) = F (k,y) := by
    obtain ⟨k,hk⟩ := k
    induction k with
    | zero =>
      by_cases h : 0 < m
      · let i : Fin m := ⟨0,h⟩
        apply cycle_off hp size (fun x => F (⟨0,hk⟩,x)) (D.tie i).u (D.tie i).v
        intro x hx
        apply keep _ _ ((circle_pos _ _ _).mpr (Or.inl rfl))
        intro j l eq
        obtain ⟨hl,e⟩ := side_match j (D.tie j) l eq
        have a := congrArg Fin.val hl
        have ji : j = i := by
          cases l <;> simp [level] at a <;> apply Fin.ext <;> simp [i] <;> omega
        exact hx (ji ▸ e : s(x,p x) = (D.tie i).code)
      · apply fromCycle hp (F:=fun x => F (⟨0,hk⟩,x))
        intro x
        exact keep _ _ ((circle_pos _ _ _).mpr (Or.inl rfl)) (fun j => (h j.pos).elim)
    | succ k ih =>
      let prev : Fin m := ⟨k,by omega⟩
      let w : Fin (m+1) := ⟨k+1,hk⟩
      have glued : F (w,(D.tie prev).u) = F (w,(D.tie prev).v) :=
        (left prev).symm.trans ((ih (by omega) _ _).trans (right prev))
      have pass (x) (free : ∀ i : Fin m, i.val = k+1 → s(x,p x) ≠ (D.tie i).code) :
          F (w,x) = F (w,p x) := by
        by_cases eq : s(x,p x) = (D.tie prev).code
        · rcases Sym2.eq_iff.mp eq with ⟨e,f⟩|⟨e,f⟩
          · exact (congrArg (fun y => F (w,y)) e).trans
              (glued.trans (congrArg (fun y => F (w,y)) f.symm))
          · exact (congrArg (fun y => F (w,y)) e).trans
              (glued.symm.trans (congrArg (fun y => F (w,y)) f.symm))
        apply keep _ _ ((circle_pos _ _ _).mpr (Or.inl rfl))
        intro i l h
        obtain ⟨hl,he⟩ := side_match i (D.tie i) l h
        have a := congrArg Fin.val hl
        cases l <;> simp [w,level] at a
        · exact free _ a.symm he
        · have e : i = prev := Fin.ext a.symm
          exact eq (e ▸ he)
      by_cases h : k+1 < m
      · let i : Fin m := ⟨k+1,h⟩
        apply cycle_off hp size (fun x => F (w,x)) (D.tie i).u (D.tie i).v
        intro x hx
        exact pass x (fun j hj => (show j=i from Fin.ext hj).symm ▸
          (show s(x,p x) ≠ (D.tie i).code from hx))
      · exact fromCycle hp (F:=fun x => F (w,x)) (fun x => pass x (fun j hj => by omega))
  have all (k : Fin (m+1)) (x y : X) : F (k,x) = F (0,y) := by
    obtain ⟨k,hk⟩ := k
    induction k generalizing x with
    | zero => exact row_const _ x y
    | succ k ih =>
      let i : Fin m := ⟨k,by omega⟩
      exact (row_const _ x (D.tie i).u).trans ((left i).symm.trans (ih (D.tie i).u (by omega)))
  exact fun x y => (all _ x.2 y.2).trans (all _ y.2 y.2).symm

end Plan
end Layers
end
end SixBridge
