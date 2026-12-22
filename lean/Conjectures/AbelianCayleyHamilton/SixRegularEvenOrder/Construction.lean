import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Rails

namespace SixBridge.Layers
noncomputable section
open Equiv CaySq Finset
variable {X : Type} {m : ℕ} {T : Perm X} {V : Perm (Board m X)}
  {R S : Rail X} {swap : Bool}

lemma different (h : R.far S) (w : Bool) (i : ℕ)
    {a b : Bool} (ne : a ≠ b) :
    (select R S w i a).far (select R S w i b) := by
  cases a <;> cases b <;> first | exact (ne rfl).elim | skip
  all_goals unfold select; split <;> first | exact h | exact h.symm

lemma vertical_ok (c : Climb m T V) (h : R.far S) (w : Bool) :
    Legal (circle V) (cross R S w) := by
  constructor
  · rintro ⟨a,i⟩ j e
    have n : i.castSucc ≠ i.succ := by
      intro f; have := congrArg Fin.val f; simp at this
    cases j <;> exact n (congrArg Prod.fst e)
  · rintro ⟨a,i⟩ j
    rw [circle_pos]
    left
    cases j <;> exact c.up _ _
  · rintro ⟨a,i⟩ u ⟨b,j⟩ v eq
    simp only [cross,col_eq] at eq
    obtain ⟨rfl,e⟩ := col_match eq
    by_cases ab : a = b
    · subst b
      exact ⟨rfl,(select R S w i.val a).bar_inj _ e⟩
    · exact (different h w i.val ab _ (Rail.bar_hit _ i.val u)
        (e.symm ▸ (select R S w i.val b).bar_hit i.val v)).elim

def Site (R S : Rail X) (i : ℕ) (z : X) : Prop :=
  (z=R.x ∨ z=R.tip i) ∨ (z=S.x ∨ z=S.tip i)

lemma Site.right {i : ℕ} {x : X} (h : Site R S i x) : Site S R i x := Or.symm h

lemma Site.touch {i : ℕ} {x : X} (h : Site R S i x) : R.hit x ∨ S.hit x := by
  rcases h with (rfl|rfl)|(rfl|rfl)
  · exact .inl (.inl rfl)
  · exact .inl (R.tip_hit _)
  · exact .inr (.inl rfl)
  · exact .inr (S.tip_hit _)

lemma free_run (h : R.far S) (i : ℕ) : ¬ Site R S i (R.tip (i+1)) := by
  rintro ((e|e)|(e|e))
  · exact R.tip_ne _ e.symm
  · exact R.tip_flip _ e.symm
  · exact h _ (R.tip_hit _) (.inl e)
  · exact h _ (R.tip_hit _) (e.symm ▸ S.tip_hit i)

lemma vertical [Fintype X] (c : Climb m T V) (h : R.far S) (w : Bool)
    (hm : 0 < m) (nf : ∀ x, T x ≠ x) (bd : Boundary T R S m) :
    Round (patch (circle V) (cross R S w)) := by
  apply Legal.round (regular V) (vertical_ok c h w)
  intro F keep lower upper
  have wrap (x : X) : F (Fin.last m,x) = F (0,T x) := by
    apply keep _ _ ((circle_pos _ _ _).mpr (.inl (c.wrap x)))
    rintro ⟨a,i⟩ j eq
    simp only [cross,col_eq,Sym2.eq_iff,Prod.mk.injEq] at eq
    rcases eq with ⟨⟨e,_⟩,_⟩|⟨⟨_,b⟩,_,e⟩
    · have := congrArg Fin.val e
      simp at this
      omega
    · exact nf x (e.trans b.symm)
  have stay (i : Fin m) (x) (hx : ¬ Site R S i.val x) : F (i.castSucc,x) = F (i.succ,x) := by
    apply keep _ _ ((circle_pos _ _ _).mpr (.inl (c.up i x)))
    rintro ⟨a,j⟩ k eq
    simp only [cross,col_eq] at eq
    obtain ⟨rfl,e⟩ := col_match eq
    apply hx
    rcases picked R S w i.val a with q|q <;> rw [q] at e
    · left; cases k; exact .inl e; exact .inr e
    · right; cases k; exact .inl e; exact .inr e
  have strip (U : Rail X) (choose : ∀ i, ∃ j, select R S w i j = U)
      (avoid : ∀ i, ¬ Site R S i (U.tip (i+1))) : U.Strip F := by
    refine ⟨?_,?_,fun i => stay i _ (avoid _)⟩
    · intro i
      obtain ⟨j,hj⟩ := choose i.val
      have a := lower (j,i)
      simp only [cross,hj] at a
      exact a
    · intro i
      obtain ⟨j,hj⟩ := choose i.val
      have a := upper (j,i)
      simp only [cross,hj] at a
      exact a
  have r := strip R (pick_left R S w) (free_run h)
  have s := strip S (pick_right R S w) (fun i e => free_run h.symm i e.right)
  have plain (x) (e : ¬ R.hit x) (f : ¬ S.hit x) (i : Fin (m+1)) :
      F (0,x) = F (i,x) := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => rfl
    | succ i ih =>
      apply (ih (by omega)).trans
      exact stay ⟨i,by omega⟩ x (fun a => a.touch.elim e f)
  obtain ⟨ra,rb,rc⟩ := r.ends hm
  obtain ⟨sa,sb,sc⟩ := s.ends hm
  have low := bd (fun x => F (0,x)) (fun x => F (Fin.last m,x)) wrap
    (fun x a b => plain x a b _) ra rb rc sa sb sc
  have hi (x : X) : F (Fin.last m,x) = F (0,R.x) := (wrap x).trans (low _ _)
  have all (i : Fin (m+1)) (x : X) : F (i,x) = F (0,R.x) := by
    by_cases a : R.hit x
    · exact r.uniform hm _ (fun t _ => low t _) (fun t _ => hi t) _ _ a
    by_cases b : S.hit x
    · exact s.uniform hm _ (fun t _ => low t _) (fun t _ => hi t) _ _ b
    exact (plain x a b i).symm.trans (low _ _)
  exact fun x y => (all _ _).trans (all _ _).symm

variable {p q : Perm X}
structure Layout (p q T : Perm X) (m : ℕ) where
  r : Rail X
  s : Rail X
  dis : r.far s
  swap : Bool
  red : ∀ i : ℕ, ((select r s swap i false).bar i).fits p
  blue : ∀ i : ℕ, ((select r s swap i true).bar i).fits q
  bd : Boundary T r s m

namespace Layout
variable (D : Layout p q T m)
def seq (a : Bool) (i : Fin m) := (select D.r D.s D.swap i.val a).bar i.val

lemma apart (a : Bool) (i j : Fin m) (h : i.val+1 = j.val) :
    (D.seq a i).code ≠ (D.seq a j).code := by
  unfold seq
  rw [← h]
  rcases picked D.r D.s D.swap i.val a with e|e <;>
    rcases picked D.r D.s D.swap (i.val+1) a with f|f <;> rw [e,f]
  · exact D.r.side_ne _
  · exact D.dis.diff _ _
  · exact D.dis.symm.diff _ _
  · exact D.s.side_ne _

def redPlan : Plan m p := ⟨D.seq false,fun i => D.red i.val,D.apart false⟩
def bluePlan : Plan m q := ⟨D.seq true,fun i => D.blue i.val,D.apart true⟩

include D in
theorem solve [Fintype X] (hp : p.IsCycleOn Set.univ) (hq : q.IsCycleOn Set.univ)
    (size : 3 ≤ Fintype.card X) (ht : T.IsCycleOn Set.univ) (c : Climb m T V) (hm : 0 < m) :
    ∃ a b d : Net (Board m X), Round a ∧ Round b ∧ Round d ∧
      circle (lay m p) + circle (lay m q) + circle V = a + b + d := by
  refine ⟨D.redPlan.paint,D.bluePlan.paint,patch (circle V) (cross D.r D.s D.swap),
    D.redPlan.connected hp size,D.bluePlan.connected hq size,vertical c D.dis _ hm (no_fixed ht size) D.bd,?_⟩
  let B (i : Bool × Fin m) := cross D.r D.s D.swap i
  have opposite (i : Bool × Fin m) : (B i).gain = -(sq i.2 (D.seq i.1 i.2)).gain := by
    unfold Box.gain
    rw [neg_sub]; rfl
  have e : (∑ i : Bool × Fin m, (B i).gain) =
      -(∑ i, (D.bluePlan.boxes i).gain) + -(∑ i, (D.redPlan.boxes i).gain) := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,opposite,sum_neg_distrib,neg_add]
    rfl
  change _ = D.redPlan.paint + D.bluePlan.paint + patch (circle V) B
  simp only [Plan.paint,patch,e]
  abel

end Layout
end
end SixBridge.Layers
