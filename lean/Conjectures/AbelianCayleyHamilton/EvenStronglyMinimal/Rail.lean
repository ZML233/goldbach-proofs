import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Track

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

open HamOdd.Thin Net
variable {Q A I : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {r : I → Perm A} {p : I → Perm Q} {i : I} {x : Q} {P : Perm Q}
  {U : Finset Q} {T : Strip w} {L : List Q} {paint : Q → ℤ}

namespace Rail
variable [DecidableEq Q]
def use (P : Perm Q) (x : Q) (T : Strip w) (paint : Q → ℤ) (y : Q) (j : Fin w) :=
  if y=x then T.side false j else if y=P x then T.side true j else j=(paint y : Fin w)

def plot (P : Perm Q) (x : Q) (U : Finset Q) (T : Strip w) (paint : Q → ℤ) : Plot U w where
  cap _ := False
  useAt := use P x T paint
  live y _ := by
    unfold use
    by_cases e : y=x
    · simp only [if_pos e]; exact T.live _
    by_cases a : y=P x
    · simp only [if_neg e,if_pos a]; exact T.live _
    exact ⟨_,by rw [if_neg e,if_neg a]⟩
  sep y _ := by
    unfold use
    by_cases e : y=x
    · simp only [if_pos e]; exact T.sparse _
    by_cases a : y=P x
    · simp only [if_neg e,if_pos a]; exact T.sparse _
    simp only [if_neg e,if_neg a]
    exact fun j u z => (HamOdd.three_ne (T.long.trans_lt T.bound) j).1 (u.trans z.symm)
  full _ _ h := h.elim

lemma left (j) : use P x T paint x j ↔ T.side false j := by simp [use]
lemma right (h : Sat.Space P x) (j) : use P x T paint (P x) j ↔ T.side true j := by
  simp [use,h.ab.symm]
lemma extra {y} (e : y≠x) (a : y≠P x) (j) :
    use P x T paint y j ↔ j=(paint y : Fin w) := by simp [use,e,a]

variable [Fintype Q]

omit [DecidableEq Q] in
lemma outside (o : Ordered P U x L) {z} (h : z ∈ L) : z≠x ∧ z≠P x := by
  have a := List.pairwise_cons.mp o.sorted
  have b := (List.pairwise_cons.mp a.2).1 _ h
  have c := a.1 _ (List.mem_cons.mpr (.inr h))
  exact ⟨fun e => lt_irrefl _ (by simpa only [e] using c),
    fun e => lt_irrefl _ (by simpa only [e] using b)⟩

variable (C : Chart v (r i) π (p i) ((p i).symm x) w)

lemma block (hx : Sat.Space (p i) x) (o : Ordered (p i) U x L) :
    ∃ e g, ((plot (p i) x U T paint).patch C).Block C T x e g := by
  let e : ↥U := ⟨x,(o.mem _).mp (by simp)⟩
  let g : ↥U := ⟨p i x,(o.mem _).mp (by simp)⟩
  refine ⟨e,g,⟨hx.ab,hx.ac,hx.bc⟩,rfl,rfl,
    funext fun j => C.step _ j (mt (p i).eq_symm_apply.mp hx.ab.symm),
    funext fun j => C.step _ j (mt (p i).eq_symm_apply.mp hx.ac.symm),
    ⟨id,id⟩,fun j => left j,fun j => right hx j,?_⟩
  intro b ne ng
  have h : b.val ≠ x := fun t => ne (Subtype.ext t)
  have k : b.val ≠ p i x := fun t => ng (Subtype.ext t)
  refine ⟨id,?_⟩
  change ∀ j l, use (p i) x T paint b j → use (p i) x T paint b l → j=l
  simp only [extra h k]; grind only

lemma exposed (o : Ordered (p i) U x L) :
    Exposed ((plot (p i) x U T paint).patch C) (Sat.group (p i) x) C L
      (fun e => (paint e : Fin w)) := by
  let M := plot (p i) x U T paint
  have main (e : ↥U) (h : e.val ≠ x) (k : e.val ≠ p i x) : e.val ∈ L := by
    have t := (o.mem _).mpr e.property
    simpa [h,k] using t
  intro u hu h
  rcases ((M.patch C).D.writes_iff _).mp hu with ⟨e,j,hj,rfl⟩|⟨e,j,hj,rfl⟩
  · rw [M.left,C.col] at h ⊢
    have ne : e.val ≠ x := fun t => h (.inl t)
    have ng : e.val ≠ p i x := fun t => h (.inr (.inl t))
    change use (p i) x T paint e j at hj
    rw [extra ne ng] at hj
    exact ⟨_,main e ne ng,.inl rfl,congrArg _ hj⟩
  have he : π ((M.patch C).D.right e j) = p i e.val := (M.patch C).D.rightCol _ _
  rw [he] at h
  have ne : e.val ≠ x := fun t => h (.inr (.inl (congrArg _ t)))
  have ng : e.val ≠ p i x := fun t => h (.inr (.inr (congrArg _ t)))
  have ns : e.val ≠ (p i).symm x := fun t => h (.inl ((p i).eq_symm_apply.mp t))
  have t : use (p i) x T paint e j := (M.right_use C e j id).mp hj
  rw [extra ne ng] at t
  rw [he,M.right C _ _ ns,t]
  exact ⟨_,main e ne ng,.inr rfl,rfl⟩

omit [DecidableEq Q] [Fintype Q] in
lemma end_free (B : Bands v (r i) w) (H : Track L T paint)
    (m : T.more=true) (cnt : T.n+1=B.t ∨ T.n=B.t ∧ Odd B.t) :
    ¬ T.side false (C.delta + T.tip) := by
  letI : NeZero B.t := ⟨by have := B.large; omega⟩
  rintro ⟨j,hj,_,eq⟩
  have e := B.right (C.pt ((p i).symm x) T.tip)
  rw [C.finish,(p i).apply_symm_apply,←eq,Strip.atRank,H.cut,stamp,if_pos hj,
    Strip.tip,H.cut,Strip.level,Strip.level,C.band_num B x x,C.band_num B _ x] at e
  have lt : T.len < B.t := by simp only [Strip.n,m,Bool.toNat_true] at cnt; omega
  have h := congrArg Fin.val (add_left_cancel e)
  rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (hj.trans lt),Nat.mod_eq_of_lt lt] at h
  exact hj.ne h

lemma apart (hp : (p i).IsCycleOn Set.univ) (hx : Sat.Space (p i) x)
    (o : Ordered (p i) U x L) (B : Bands v (r i) w) (H : Track L T paint)
    (cnt : T.n+1=B.t ∨ T.n=B.t ∧ Odd B.t)
    (safe : (p i).symm x ∈ U → T.more=true) :
    ((plot (p i) x U T paint).patch C).D.Apart := by
  have fst := H.pos
  have root : x ∈ U := (o.mem _).mp (by simp)
  have mem (j) (hj : j < L.length) : L[j] ∈ U := o.incl (List.getElem_mem hj)
  have last (j) (hj : j<L.length) (a : j+1=L.length) : Gap (p i) U L[j] x :=
    last_gap hp o.sorted o.mem (i:=j+2) (by simp; omega) (by simp; omega)
  have pair (j) (hj : j+1<L.length) : Gap (p i) U L[j] L[j+1] :=
    next_gap hp o.sorted o.mem (i:=j+2) (by simp; omega)
  apply Plot.apart
  · intro y hy ne
    refine ⟨id,?_⟩
    intro t ht hn
    change use (p i) x T paint y t at ht
    change ¬use (p i) x T paint (p i y) t
    have out := mt (p i).eq_symm_apply.mpr ne
    rcases List.mem_cons.mp ((o.mem _).mpr hy) with rfl|a
    · rw [left] at ht
      rw [right hx]
      exact T.arms_disjoint ht
    rcases List.mem_cons.mp a with rfl|a
    · have g : Gap (p i) U (p i x) L[0] := next_gap hp o.sorted o.mem (i:=1) (by simp; omega)
      have z := outside o (List.getElem_mem fst)
      rw [right hx] at ht
      rw [gap_unique (gap_one _ _ _) g hn (mem _ fst),extra z.1 z.2,H.first]
      exact fun e => H.clear (.inr (e ▸ ht))
    have g := outside o a
    rw [extra g.1 g.2] at ht
    subst t
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem a
    by_cases h : j+1<L.length
    · have z := outside o (List.getElem_mem h)
      rw [gap_unique (gap_one _ _ _) (pair _ h) hn (mem _ h),extra z.1 z.2]
      exact H.steps.ne (T.long.trans_lt T.bound) _ h
    exact (out (gap_unique (gap_one _ _ _) (last _ hj (by omega)) hn root)).elim
  intro e he t ht _
  have h : p i e.val=x := (p i).eq_symm_apply.mp he
  have m := safe (he ▸ e.property)
  have z : use (p i) x T paint e.val t :=
    ((plot (p i) x U T paint).right_use C e t id).mp ht
  have ne : e.val ≠ x := fun a => hx.ab (h.symm.trans (congrArg _ a))
  have ng : e.val ≠ p i x := fun a => hx.ac (h.symm.trans (congrArg _ a))
  rw [extra ne ng] at z
  subst t
  change ¬use (p i) x T paint (p i ((p i).symm x)) _
  rw [(p i).apply_symm_apply,left]
  have l := (o.mem _).mpr e.property
  simp only [List.mem_cons,ne,ng,false_or] at l
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem l
  rw [←eq] at h ⊢
  have endj : j+1=L.length := by
    by_contra a
    have n : j+1<L.length := by omega
    have e' : L[j+1]=x := (gap_unique (pair _ n) (gap_one _ _ _) (mem _ n) (h.symm ▸ root)).trans h
    exact (outside o (List.getElem_mem n)).1 e'
  rw [(H.stop _ hj endj).1 m,H.first]
  exact end_free C B H m cnt

end Rail

end EvenLift
