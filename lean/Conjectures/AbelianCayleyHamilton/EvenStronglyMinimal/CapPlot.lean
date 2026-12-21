import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.ChooseColors

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

open HamOdd.Thin Net

variable {Q A I : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {r : I → Perm A} {p : I → Perm Q} {i : I} {U : Finset Q} {q : Q} {L : List Q}

/- Outside the reserved columns, each switch comes from an incident
   edge of the ordered list and uses that edge's assigned level. -/
def Exposed (B : Patch v π r p w i U) (core : Q → Prop)
    (C : Chart v (r i) π (p i) q w) (L : List Q) (color : Q → Fin w) :=
  ∀ u, B.D.writes u → ¬core (π u) →
    ∃ e ∈ L, Incident (p i) e (π u) ∧ u = C.pt (π u) (color e)

def Steps (L : List Q) (f : Q → Fin w) :=
  ∀ j (h : j+1 < L.length), f L[j+1] = f L[j]+1 ∨ f L[j] = f L[j+1]+1

lemma Steps.ne {f : Q → Fin w} (s : Steps L f) (hw : 3 ≤ w) (j) (h : j+1<L.length) :
    f L[j] ≠ f L[j+1] := by
  rcases s j h with e|e
  · rw [e]; exact (HamOdd.three_ne hw _).1
  rw [e]; exact (HamOdd.three_ne hw _).1.symm

lemma walkSteps {wrap : Prop} {F : ℕ → Prop} {paint : Q → ℤ}
    (s : Colors.spread (Colors.slots wrap L.length) F)
    (painted : ∀ j (hj : j < L.length), paint L[j] = Colors.walk wrap L.length F j)
    (even : wrap → Odd L.length) :
    Steps L (fun x => (paint x : Fin w)) := by
  intro j hj
  simp only [painted]
  rcases Colors.walk_step s even hj with e|e
  · left; rw [e,Int.cast_add,Int.cast_one]
  right; rw [e,Int.cast_add,Int.cast_one]

lemma walkParity {F : ℕ → Prop} {paint : Q → ℤ}
    (hw : Even w)
    (painted : ∀ j (hj : j < L.length), paint L[j] = Colors.walk False L.length F j)
    (j) (hj : j < L.length) :
    evenAt (paint L[j] : Fin w) ↔ ¬Even j := by
  have z : evenAt (0 : Fin w) := by simp [evenAt]
  have a : ¬evenAt (1 : Fin w) := by simpa using (upEq hw 0).not.mpr (not_not.mpr z)
  have b : ¬evenAt (-1 : Fin w) := by simpa using (downEq hw 0).not.mpr (not_not.mpr z)
  have c : evenAt (2 : Fin w) := by rw [show (2:Fin w)=1+1 by ring,upEq hw]; exact a
  rw [painted,Colors.walk,show Colors.point False L.length j=j by simp [Colors.point]]
  unfold Colors.height
  split_ifs <;> simp_all only [Int.cast_neg,Int.cast_one,Int.cast_ofNat,Int.cast_zero] <;> tauto

lemma pairsOf {L : List Q} {f : Q → Fin w} (even : Even L.length)
    (parity : ∀ j (hj : j < L.length), evenAt (f L[j]) ↔ ¬Even j)
    (s : Steps L f) : Pairs (L.map f) := by
  match L with
  | [] => exact .nil
  | [x] => simp at even
  | x::y::l =>
    have odd : ¬evenAt (f x) := fun h => (parity 0 (by simp)).mp h Even.zero
    refine .cons odd (s 0 (by simp)) (pairsOf (L:=l) ?_ ?_ ?_)
    · simpa [Nat.even_add_one] using even
    · intro j hj
      have hj' : j+2 < (x::y::l).length := by simp; omega
      rw [show (f l[j])=(f (x::y::l)[j+2]) by rfl,parity]; simp [Nat.even_add_one]
    intro j hj
    exact s (j+2) (by simp; omega)
termination_by L.length

namespace Crown
variable (U : Finset Q) (q : Q) (f : Q → Fin w) (hw : Even w) (hl : 3 ≤ w)
open Classical in
def plot (hw : Even w) (hl : 3 ≤ w) : Plot U w where
  cap x := x=q
  useAt x j := if x=q then ¬evenAt j else j=f x
  live x _ := by
    by_cases h : x=q
    · refine ⟨0+1,?_⟩
      rw [if_pos h,upEq hw]; simp [evenAt]
    exact ⟨f x,by rw [if_neg h]⟩
  sep x _ j := by
    split
    · rw [upEq hw]; tauto
    intro e g
    exact (HamOdd.three_ne hl j).1 (e.trans g.symm)
  full x _ hx j := by rw [if_pos hx,if_pos hx,upEq hw]; tauto

variable {U q f hw hl}
lemma first (j) : (plot U q f hw hl).useAt q j ↔ ¬evenAt j := by simp [plot]

lemma other {x} (h : x≠q) (j) :
    (plot U q f hw hl).useAt x j ↔ j=f x := by simp [plot,h]

variable [Fintype Q] (C : Chart v (r i) π (p i) q w)

lemma simple (e : ↥U) (h : e.val ≠ q) :
    ((plot U q f hw hl).patch C).D.Simple e := by
  refine ⟨h,?_⟩
  change ∀ j k, (plot U q f hw hl).useAt e.val j → (plot U q f hw hl).useAt e.val k → j=k
  simp only [other h]; grind only

lemma away (o : CapOrder (p i) U q L) (x) (hx : x ∈ L) : x≠q := by
  have h := (List.pairwise_cons.mp o.sorted).1 _ hx
  intro e
  rw [e] at h
  exact lt_irrefl _ h

lemma apart (hp : (p i).IsCycleOn Set.univ) (o : CapOrder (p i) U q L)
    (len : 0<L.length) (even : Even L.length)
    (shift : evenAt C.delta) (s : Steps L f)
    (parity : ∀ j (hj : j < L.length), evenAt (f L[j]) ↔ ¬Even j) :
    ((plot U q f hw hl).patch C).D.Apart := by
  have mem (j) (hj : j < L.length) : L[j] ∈ U :=
    (o.mem _).mp (List.mem_cons.mpr (.inr (List.getElem_mem hj)))
  apply Plot.apart
  · intro x hx ne
    refine ⟨ne,?_⟩
    intro t ht hn
    obtain rfl := (other ne _).mp ht
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ((List.mem_cons.mp ((o.mem _).mpr hx)).resolve_left ne)
    by_cases h : j+1<L.length
    · have g : Gap (p i) U L[j] L[j+1] :=
        next_gap hp o.sorted o.mem (i:=j+1) (by simp; omega)
      have eq := gap_unique (gap_one _ _ _) g hn (mem _ h)
      rw [eq,other (away o _ (List.getElem_mem h))]
      exact s.ne hl j h
    have g : Gap (p i) U L[j] q :=
      last_gap hp o.sorted o.mem (i:=j+1) (by simp; omega) (by simp; omega)
    have eq := gap_unique (gap_one _ _ _) g hn ((o.mem _).mp (by simp))
    rw [eq,first,parity]
    rw [Nat.even_iff] at even
    rw [Nat.even_iff]
    omega
  intro e he t ht hn
  have g : Gap (p i) U q L[0] := next_gap hp o.sorted o.mem (i:=0) (by simp; omega)
  have eq := gap_unique (gap_one _ _ _) g hn (mem _ len)
  rw [eq,other (away o _ (List.getElem_mem len))]
  have z := (((plot U q f hw hl).patch C).D.types e t).mp ht
  rw [ite_eq_left (show ((plot U q f hw hl).patch C).D.cap e from he)] at z
  change ¬(plot U q f hw hl).useAt e.val t at z
  rw [he,first] at z
  have ev := (plusEq hw _ _).mpr (iff_of_true shift (not_not.mp z))
  intro bad
  rw [bad,parity] at ev
  exact ev Even.zero


def core (P : Perm Q) (q x : Q) := x=q ∨ x=P q

lemma exposed (o : CapOrder (p i) U q L) :
    Exposed ((plot U q f hw hl).patch C) (core (p i) q) C L f := by
  let M := plot U q f hw hl
  have main (e : ↥U) (he : e.val ≠ q) : e.val ∈ L :=
    (List.mem_cons.mp ((o.mem _).mpr e.property)).resolve_left he
  intro u hu h
  rcases ((M.patch C).D.writes_iff _).mp hu with ⟨e,j,hj,rfl⟩|⟨e,j,hj,rfl⟩
  · rw [M.left,C.col] at h ⊢
    have ne : e.val ≠ q := fun t => h (.inl t)
    change (plot U q f hw hl).useAt e.val j at hj
    rw [other ne] at hj
    exact ⟨_,main e ne,.inl rfl,congrArg _ hj⟩
  have he : π ((M.patch C).D.right e j) = p i e.val := (M.patch C).D.rightCol _ _
  rw [he] at h
  have ne : e.val ≠ q := fun t => h (.inr (congrArg _ t))
  have t : (plot U q f hw hl).useAt e.val j := (M.right_use C e j ne).mp hj
  rw [other ne] at t
  rw [he,M.right C _ _ ne,t]
  exact ⟨_,main e ne,.inr rfl,rfl⟩

lemma sound [Fintype A] (hp : (p i).IsCycleOn Set.univ)
    (o : CapOrder (p i) U q L) (len : 0<L.length) (even : Even L.length)
    (shift : evenAt C.delta) (s : Steps L f)
    (parity : ∀ j (hj : j < L.length), evenAt (f L[j]) ↔ ¬Even j) :
    ((plot U q f hw hl).patch C).Sound (core (p i) q) := by
  let M := plot U q f hw hl
  have seam : q ∈ U := (o.mem _).mp (by simp)
  have B : (M.patch C).D.Capped i C :=
    { L := L
      color := f
      order := o.sorted
      pairs := pairsOf even parity s
      all := fun e _ => (o.mem _).mpr e.property
      seam := ⟨⟨q,seam⟩,rfl,rfl,rfl,fun j => first (U:=U) (q:=q) (f:=f) (hw:=hw) (hl:=hl) j⟩
      extra := by
        intro x hx
        have m := (o.mem _).mp (List.mem_cons.mpr (.inr hx))
        refine ⟨⟨x,m⟩,rfl,rfl,simple C _ (away o _ hx),?_⟩
        change M.useAt x (f x)
        exact (other (U:=U) (hw:=hw) (hl:=hl) (f:=f) (away o _ hx) _).mpr rfl }
  refine ⟨apart C hp o len even shift s parity,
    Board.regular_simple (fun e h => simple C _ h),?_,B.conn hp hw hl shift⟩
  intro e h
  have he : e.val = q := by
    by_contra ne
    exact h (simple C _ ne)
  exact ⟨.inl he,.inr (congrArg _ he)⟩

end Crown

end EvenLift
