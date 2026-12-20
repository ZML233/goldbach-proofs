import Conjectures.ArxivProblems.FrameStewart.ReplayCore

/-
SPDX-License-Identifier: Apache-2.0

Ported and consolidated for L-arxiv-problems-frame-stewart from
agolkjaoi/frame-stewart-lean (PALOMAR-2026-12-19-000099, commit 941154e5).

Upstream notice (MIT License):
Copyright (c) 2026 agolkjaoi

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

section ModHanoiReplayGeometry

/-! Reducing a possible failure on five pegs to two ordered exterior disks. -/
namespace Hanoi.Replay
open Essential

variable {m t : Nat} {c : Board m 5} {xs ys : List (Move m 5)} {P Q : Fin 5}

structure Arms (c : Board m 5) (xs ys : List (Move m 5)) (P Q : Fin 5) : Prop where
  ne : P ≠ Q
  left : LegalPath c xs
  right : LegalPath c ys
  offL : Avoids P (word c xs)
  offR : Avoids Q (word c ys)
  cover : ∀ i, Visits xs i ∨ Visits ys i

theorem Arms.swap (h : Arms c xs ys P Q) : Arms c ys xs Q P :=
  ⟨h.ne.symm,h.right,h.left,h.offR,h.offL,fun i => (h.cover i).symm⟩

theorem Arms.leftFree (h : Arms c xs ys P Q) (t : Nat) :
    Free t (count (Visits xs)) (word c xs) :=
  freeFourOff t (active c xs h.left) h.offL

theorem Arms.rightTower (h : Arms c xs ys P Q) (t : Nat) {A : Fin 5}
    (tower : Tower (count (fun i => ¬Visits xs i)) A (word c ys)) :
    Paid t m (word c xs) (word c ys) :=
  Paid.combine (h.leftFree t) (towerFourOff t tower h.offR) (Nat.le_of_eq (count_compl _).symm)

theorem Arms.rightStack (h : Arms c xs ys P Q) (t : Nat) (A : Fin 5)
    (stacked : ∀ i, ¬Visits xs i → c i = A) : Paid t m (word c xs) (word c ys) := by
  apply h.rightTower t (A := A)
  exact towerGroup _ _ _ h.right (fun i hi => (h.cover i).resolve_left hi) A
    (fun i hi ne => False.elim (ne (stacked i hi)))

/-- No peg holds exclusive disks of opposite arms. -/
theorem Arms.separate (h : Arms c xs ys P Q) {i j : Fin m}
    (x : ¬Visits ys i) (y : ¬Visits xs j) : c i ≠ c j := by
  have xi := (h.cover i).resolve_right x
  have yj := (h.cover j).resolve_left y
  by_cases lt : i < j
  · exact fun eq => (barrier i j lt c ys h.right x).1 eq.symm yj
  by_cases eq : i = j
  · subst i; exact False.elim (y xi)
  exact fun e => (barrier j i (by omega) c xs h.left y).1 e xi

private theorem fourCover (a b d e x : Fin 4) (ab : a ≠ b) (ad : a ≠ d) (ae : a ≠ e)
    (bd : b ≠ d) (be : b ≠ e) (de : d ≠ e) (xb : x ≠ b) (xd : x ≠ d) :
    x = a ∨ x = e := by omega

theorem fiveCover {A B D E F x : Fin 5}
    (ab : A ≠ B) (ad : A ≠ D) (ae : A ≠ E) (af : A ≠ F)
    (bd : B ≠ D) (be : B ≠ E) (bf : B ≠ F)
    (de : D ≠ E) (df : D ≠ F) (ef : E ≠ F)
    (xb : x ≠ B) (xd : x ≠ D) (xf : x ≠ F) : x = A ∨ x = E := by
  have ne {i j : Fin 5} (a : i ≠ F) (b : j ≠ F) (h : i ≠ j) :
      omitPeg F i ≠ omitPeg F j := fun eq => h (omit_inj a b eq)
  exact (fourCover _ _ _ _ _ (ne af bf ab) (ne af df ad) (ne af ef ae) (ne bf df bd)
    (ne bf ef be) (ne df ef de) (ne xf bf xb) (ne xf df xd)).imp
    (omit_inj xf af) (omit_inj xf ef)

def Exterior (c : Board m 5) (ys : List (Move m 5)) (Q : Fin 5) (i : Fin m) :=
  ¬Visits ys i ∧ c i ≠ Q

theorem Arms.firstExterior (h : Arms c xs ys P Q)
    (fails : ¬Paid t m (word c xs) (word c ys)) :
    ∃ f, Exterior c ys Q f ∧ ∀ i, Exterior c ys Q i → f ≤ i := by
  have ex : ∃ i, Exterior c ys Q i := by
    apply Classical.byContradiction
    intro no
    exact fails (h.swap.rightStack t Q (fun i ni =>
      Classical.byContradiction (fun ne => no ⟨i,ni,ne⟩))).swap
  obtain ⟨i,hi⟩ := ex
  have nn : ∃ k, ∃ j, Exterior c ys Q j ∧ j.val = k := ⟨_,i,hi,rfl⟩
  obtain ⟨_,⟨f,hf,rfl⟩,least⟩ := least_witness nn
  exact ⟨f,hf,fun j hj => least _ ⟨j,hj,rfl⟩⟩

/-- A second exterior blocker earlier than g leaves only P and c g
available to the largest exclusive disks on the right. -/
theorem twoBlocked_tower (ne : P ≠ Q) (right : LegalPath c ys)
    (offR : Avoids Q (word c ys)) (startL : ∀ {i}, Visits xs i → c i ≠ P)
    (cover : ∀ i, Visits xs i ∨ Visits ys i) {f j g : Fin m}
    (ef : Exterior c ys Q f) (ej : Exterior c ys Q j)
    (eg : Exterior c xs P g) (first : ∀ i, Exterior c xs P i → g ≤ i)
    (fg : f < g) (jg : j < g) (apart : c j ≠ c f) :
    Tower (count (fun i => ¬Visits xs i)) P (word c ys) := by
  have fp := startL ((cover f).resolve_right ef.1)
  have jp := startL ((cover j).resolve_right ej.1)
  have gq := offR.start ((cover g).resolve_left eg.1)
  have diff {i} (lt : i < g) (fixed : ¬Visits ys i) : c i ≠ c g :=
    fun e => (barrier i g lt c ys right fixed).1 e.symm ((cover g).resolve_left eg.1)
  have only {x} (xq : x ≠ Q) (xf : x ≠ c f) (xj : x ≠ c j) : x = P ∨ x = c g :=
    fiveCover ne fp.symm eg.2.symm jp.symm ef.2.symm gq.symm ej.2.symm
      (diff fg ef.1) apart.symm (diff jg ej.1).symm xq xf xj
  apply towerGroup _ _ _ right (fun i hi => (cover i).resolve_left hi)
  intro i ni ne
  have ge := first i ⟨ni,ne⟩
  have hi := high_sub i.val c ys
  have offF := locked f (show f.val ≤ i.val by omega) c ys right ef.1
  have offJ := locked j (show j.val ≤ i.val by omega) c ys right ej.1
  have offQ := offR.sub hi
  refine ⟨c g,?_⟩
  rintro ⟨a,b⟩ v
  have ab : a < b := proper _ _ right _ (hi.subset v)
  have ha : a = P ∨ a = c g := only (offQ _ v).1 (offF _ v).1 (offJ _ v).1
  have hb : b = P ∨ b = c g := only (offQ _ v).2 (offF _ v).2 (offJ _ v).2
  unfold edge; split <;> congr 1 <;> omega

theorem Arms.twoBlocked (h : Arms c xs ys P Q) (t : Nat) {f j g : Fin m}
    (ef : Exterior c ys Q f) (ej : Exterior c ys Q j)
    (eg : Exterior c xs P g) (first : ∀ i, Exterior c xs P i → g ≤ i)
    (fg : f < g) (jg : j < g) (apart : c j ≠ c f) :
    Paid t m (word c xs) (word c ys) :=
  h.rightTower t (twoBlocked_tower h.ne h.right h.offR (fun v => h.offL.start v)
    h.cover ef ej eg first fg jg apart)

/-- The unresolved geometry after choosing the earlier of the two
smallest exterior exclusive disks. -/
structure OrderedArms (t : Nat) (c : Board m 5) (xs ys : List (Move m 5))
    (P Q : Fin 5) (f g : Fin m) : Prop extends Arms c xs ys P Q where
  sizes : Remaining t m (count (Visits xs)) (count (Visits ys))
    (count (fun i => Visits xs i ∧ Visits ys i))
  outerL : Exterior c ys Q f
  outerR : Exterior c xs P g
  firstL : ∀ i, Exterior c ys Q i → f ≤ i
  firstR : ∀ i, Exterior c xs P i → g ≤ i
  order : f < g
  early : ∀ j, j < g → Exterior c ys Q j → c j = c f
  spreadL : ∀ A, ∃ i, ¬Visits ys i ∧ c i ≠ A
  spreadR : ∀ A, ∃ i, ¬Visits xs i ∧ c i ≠ A

theorem Arms.orderIf (h : Arms c xs ys P Q) (fails : ¬Paid t m (word c xs) (word c ys))
    {f g : Fin m} (ef : Exterior c ys Q f) (eg : Exterior c xs P g)
    (lf : ∀ i, Exterior c ys Q i → f ≤ i) (lg : ∀ i, Exterior c xs P i → g ≤ i)
    (lt : f < g) : OrderedArms t c xs ys P Q f g := by
  refine ⟨h,remaining (active c xs h.left) (active c ys h.right) h.offL h.offR
    (count_union h.cover) fails,ef,eg,lf,lg,lt,?_,?_,?_⟩
  · intro j jg ej
    exact Classical.byContradiction (fun ne => fails (h.twoBlocked t ef ej eg lg lt jg ne))
  · intro A
    apply Classical.byContradiction
    intro no
    exact fails (h.swap.rightStack t A (fun i ni =>
      Classical.byContradiction (fun ne => no ⟨i,ni,ne⟩))).swap
  · intro A
    apply Classical.byContradiction
    intro no
    exact fails (h.rightStack t A (fun i ni =>
      Classical.byContradiction (fun ne => no ⟨i,ni,ne⟩)))

def OrderedFive : Prop :=
  ∀ {t m : Nat} {c : Board m 5} {xs ys : List (Move m 5)} {P Q : Fin 5} {f g : Fin m},
    OrderedArms t c xs ys P Q f g → Paid t m (word c xs) (word c ys)

theorem OrderedFive.sufficesForQ (proof : OrderedFive) : QFive := by
  apply RemainingFive.sufficesForQ
  intro t n c xs ys P Q ne lx ly ax ay both _
  have h : Arms c xs ys P Q := ⟨ne,lx,ly,ax,ay,both⟩
  apply Classical.byContradiction
  intro fail
  have rev : ¬Paid t n (word c ys) (word c xs) := fun x => fail x.swap
  obtain ⟨f,ef,lf⟩ := h.firstExterior fail
  obtain ⟨g,eg,lg⟩ := h.swap.firstExterior rev
  have sep := h.separate ef.1 eg.1
  have different : f ≠ g := fun e => sep (congrArg c e)
  by_cases lt : f < g
  · exact fail (proof (h.orderIf fail ef eg lf lg lt))
  · exact rev (proof (h.swap.orderIf rev eg ef lg lf (by omega)))

/-- Geometry seen by a four-peg arm. Only the active set of xs is
used. Its original trajectory can live on more pegs. -/
structure RightData (t : Nat) (c : Board m 5) (xs ys : List (Move m 5))
    (P Q : Fin 5) (f g : Fin m) : Prop where
  ne : P ≠ Q
  right : LegalPath c ys
  offR : Avoids Q (word c ys)
  startL : ∀ {i}, Visits xs i → c i ≠ P
  cover : ∀ i, Visits xs i ∨ Visits ys i
  few : count (fun i => Visits xs i ∧ Visits ys i) ≤ t+2
  outerL : Exterior c ys Q f
  outerR : Exterior c xs P g
  firstL : ∀ i, Exterior c ys Q i → f ≤ i
  firstR : ∀ i, Exterior c xs P i → g ≤ i
  order : f < g
  early : ∀ j, j < g → Exterior c ys Q j → c j = c f

theorem OrderedArms.data {f g : Fin m} (h : OrderedArms t c xs ys P Q f g) :
    RightData t c xs ys P Q f g :=
  ⟨h.ne,h.right,h.offR,fun v => h.offL.start v,h.cover,h.sizes.few,
    h.outerL,h.outerR,h.firstL,h.firstR,h.order,h.early⟩

theorem RightData.separate {f g : Fin m} (h : RightData t c xs ys P Q f g) :
    c f ≠ c g := fun e =>
  (barrier _ _ h.order c ys h.right h.outerL.1).1 e.symm
    ((h.cover g).resolve_left h.outerR.1)

end Hanoi.Replay

end ModHanoiReplayGeometry

section ModHanoiReplayGather

/-! Gathering selected disks on the three exterior pegs. -/
namespace Hanoi.Replay
open Essential

variable {n p : Nat}

theorem count_congr {A B : Fin n → Prop} (eq : ∀ i, A i ↔ B i) : count A = count B :=
  congrArg count (funext (fun i => propext (eq i)))

theorem count_add {A B : Fin n → Prop} (apart : ∀ i, A i → B i → False) :
    count (fun i => A i ∨ B i) = count A + count B := by
  classical
  have split (ds : List (Fin n)) :
      (ds.filter (fun i => decide (A i ∨ B i))).length =
        (ds.filter (fun i => decide (A i))).length + (ds.filter (fun i => decide (B i))).length := by
    induction ds with
    | nil => rfl
    | cons i ds ih =>
      have := apart i
      by_cases a : A i <;> by_cases b : B i <;>
        simp [List.filter,a,b] at this ih ⊢ <;> omega
  simpa [count,ranks] using split (List.finRange n)

theorem count_one (i : Fin n) : count (fun j => j = i) = 1 := by
  let A := fun j => j = i
  have pos : 0 < (ranks A).length := List.length_pos_of_mem
    ((mem_ranks (A := A) (i := i)).mpr rfl)
  have hi : (ranks A).length ≤ 1 := by
    apply Nat.le_of_not_gt
    intro large
    have eq (j : Fin (ranks A).length) : (ranks A).get j = i :=
      (mem_ranks (A := A)).mp (List.get_mem _ j)
    have lt := order_get _ (ranks_sorted A) ⟨0,pos⟩ ⟨1,large⟩ (by simp [Fin.lt_def])
    rw [eq,eq] at lt
    omega
  exact Nat.le_antisymm hi pos

theorem count_remove {A : Fin n → Prop} {i : Fin n} (a : A i) :
    count (fun j => A j ∧ j ≠ i) + 1 = count A := by
  rw [← count_one i,← count_add (fun _ h e => h.2 e)]
  apply count_congr
  intro j; by_cases eq : j = i <;> simp [eq,a]

theorem lift_off {k : Nat} (P : Fin (k+2)) (i : Fin (k+1)) : liftPeg P i ≠ P := by
  unfold liftPeg
  split <;> simp [Fin.ext_iff] <;> omega

def Outside (P Q A : Fin 5) := A ≠ P ∧ A ≠ Q

theorem thirdOutside (P Q A B : Fin 5) :
    ∃ T, Outside P Q T ∧ T ≠ A ∧ T ≠ B := by
  let R := omitPeg P Q
  let f := fun x => omitPeg R (omitPeg P x)
  obtain ⟨s,sa,sb⟩ := spare_peg (by decide) (f A) (f B)
  let T := liftPeg P (liftPeg R s)
  have unlift {k : Nat} (p : Fin (k+2)) (j : Fin (k+1)) : omitPeg p (liftPeg p j) = j :=
    lift_inj p (lift_omit p _ (lift_off p j))
  have tq : T ≠ Q := by
    intro eq
    have e := congrArg (omitPeg P) eq
    exact lift_off R s ((unlift P _).symm.trans e)
  have back : f T = s := by simp [T,f,unlift]
  exact ⟨T,⟨lift_off _ _,tq⟩,fun e => sa (back.symm.trans (congrArg f e)),
    fun e => sb (back.symm.trans (congrArg f e))⟩

variable {S : Fin n → Prop} {P Q I : Fin 5} {c : Board n 5} {xs : List (Move n 5)}

structure FreeGroup (S : Fin n → Prop) (c : Board n 5) (P Q : Fin 5) : Prop where
  out : ∀ i, S i → Outside P Q (c i)
  smaller : ∀ i, S i → ∀ j, j < i → ¬S j → c j = P ∨ c j = Q

structure Gather (S : Fin n → Prop) (c : Board n 5) (P Q I : Fin 5)
    (xs : List (Move n 5)) : Prop where
  legal : LegalPath c xs
  moves : ∀ a ∈ xs, S a.1 ∧ Outside P Q a.2
  finish : ∀ i, S i → run c xs i = I

theorem Gather.fixed (h : Gather S c P Q I xs) {i : Fin n} (no : ¬S i) :
    run c xs i = c i :=
  run_stationary _ _ _ (fun a ha e => no (e ▸ (h.moves a ha).1))

theorem Gather.clean (h : Gather S c P Q I xs) (init : ∀ i, S i → Outside P Q (c i)) :
    Avoids P (word c xs) ∧ Avoids Q (word c xs) := by
  induction xs generalizing c with
  | nil => simp [Avoids,word]
  | cons a xs ih =>
    have tail : Gather S (place c a.1 a.2) P Q I xs :=
      ⟨h.legal.2,fun b hb => h.moves b (List.mem_cons_of_mem _ hb),h.finish⟩
    obtain ⟨s,b⟩ := h.moves a List.mem_cons_self
    have u := init _ s
    obtain ⟨p,q⟩ := ih tail (fun i hi => by
      by_cases e : i = a.1
      · simpa [place,e] using b
      · simpa [place,e] using init i hi)
    rw [word]
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl | m
      · unfold edge; split <;> exact (by first | exact ⟨u.1,b.1⟩ | exact ⟨b.1,u.1⟩)
      · exact p _ m
    · intro e he
      rcases List.mem_cons.mp he with rfl | m
      · unfold edge; split <;> exact (by first | exact ⟨u.2,b.2⟩ | exact ⟨b.2,u.2⟩)
      · exact q _ m

theorem FreeGroup.removeTop (h : FreeGroup S c P Q) (d : Fin n) (top : ∀ i, S i → i ≤ d) :
    FreeGroup (fun i => S i ∧ i ≠ d) c P Q := by
  refine ⟨fun i hi => h.out i hi.1,?_⟩
  intro i hi j lt no
  have := top i hi.1
  exact h.smaller i hi.1 j lt (fun sj => no ⟨sj,by omega⟩)

theorem FreeGroup.after (h : FreeGroup S c P Q)
    (moves : ∀ a ∈ xs, S a.1 ∧ Outside P Q a.2) :
    FreeGroup S (run c xs) P Q := by
  induction xs generalizing c with
  | nil => exact h
  | cons a xs ih =>
    obtain ⟨sa,ha⟩ := moves a List.mem_cons_self
    apply ih _ (fun b hb => moves b (List.mem_cons_of_mem _ hb))
    refine ⟨?_,?_⟩
    · intro i hi
      by_cases e : i = a.1
      · simpa [place,e] using ha
      · simpa [place,e] using h.out i hi
    · intro i hi j lt no
      have ne : j ≠ a.1 := fun e => no (e.symm ▸ sa)
      simpa [place,ne] using h.smaller i hi j lt no

theorem gather_bound (h : FreeGroup S c P Q) (out : Outside P Q I) :
    ∃ xs, Gather S c P Q I xs ∧ xs.length < 2^(count S) := by
  suffices main : ∀ z, ∀ (A : Fin n → Prop) (b : Board n 5) (T : Fin 5),
      count A = z → FreeGroup A b P Q → Outside P Q T →
      ∃ xs, Gather A b P Q T xs ∧ xs.length < 2^z from main _ _ _ _ rfl h out
  intro z
  induction z with
  | zero =>
    intro A b T sz _ _
    have no (i) : ¬A i := by
      intro hi
      have lt : 0 < count A := List.length_pos_of_mem (mem_ranks.mpr hi)
      omega
    exact ⟨[],⟨trivial,by simp,fun i hi => False.elim (no i hi)⟩,by simp⟩
  | succ z ih =>
    intro A b T sz free ot
    obtain ⟨r,_,off,hit⟩ := topRank n A
    rcases hit with rfl | ⟨d,rfl,hd⟩
    · have nil : ranks A = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        exact fun i hi => off i (Nat.zero_le _) i.isLt (mem_ranks.mp hi)
      simp [count,nil] at sz
    have top (i) (hi : A i) : i ≤ d :=
      Nat.le_of_not_gt (fun lt => off i lt i.isLt hi)
    let B := fun i => A i ∧ i ≠ d
    have size : count B = z := Nat.add_right_cancel ((count_remove hd).trans sz)
    have sub := free.removeTop d top
    by_cases here : b d = T
    · obtain ⟨ys,hy,len⟩ := ih B b T size sub ot
      refine ⟨ys,⟨hy.legal,fun a ha => ⟨(hy.moves _ ha).1.1,(hy.moves _ ha).2⟩,?_⟩,?_⟩
      · intro i hi
        by_cases e : i = d
        · subst i; exact (hy.fixed (i := d) (fun h => h.2 rfl)).trans here
        · exact hy.finish _ ⟨hi,e⟩
      · rw [Nat.pow_succ]; omega
    obtain ⟨R,orr,rs,rt⟩ := thirdOutside P Q (b d) T
    obtain ⟨us,hu,lenU⟩ := ih B b R size sub orr
    have hold : run b us d = b d := hu.fixed (fun h => h.2 rfl)
    have step : Legal (run b us) (d,T) := by
      simp only [Legal,hold]
      refine ⟨here,?_⟩
      intro i lt
      by_cases hi : A i
      · rw [hu.finish i ⟨hi,by omega⟩]; exact ⟨rs,rt⟩
      · rw [hu.fixed (fun hit => hi hit.1)]
        have := free.smaller d hd i lt hi
        have ho := free.out d hd
        unfold Outside at ho ot
        omega
    let pre := us ++ [(d,T)]
    have inc : ∀ a ∈ pre, A a.1 ∧ Outside P Q a.2 := by
      intro a ha
      rcases List.mem_append.mp ha with m | m
      · exact ⟨(hu.moves a m).1.1,(hu.moves a m).2⟩
      · rw [List.mem_singleton.mp m]; exact ⟨hd,ot⟩
    have ok : LegalPath b pre := (legalPath_append ..).mpr ⟨hu.legal,step,trivial⟩
    obtain ⟨vs,hv,lenV⟩ := ih B (run b pre) T size ((free.after inc).removeTop d top) ot
    refine ⟨pre ++ vs,⟨(legalPath_append ..).mpr ⟨ok,hv.legal⟩,?_,?_⟩,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with m | m
      · exact inc a m
      · exact ⟨(hv.moves a m).1.1,(hv.moves a m).2⟩
    · intro i hi
      rw [run_append]
      by_cases e : i = d
      · subst i
        rw [hv.fixed (fun h => h.2 rfl)]
        simp [pre,run_append,run,place]
      · exact hv.finish _ ⟨hi,e⟩
    · simp only [List.length_append,pre,List.length_cons,List.length_nil,Nat.pow_succ]
      omega

def Shared (xs ys : List (Move n 5)) (i : Fin n) := Visits xs i ∧ Visits ys i

variable {ys : List (Move n 5)} {t : Nat} {f g : Fin n}

theorem RightData.leftOut (h : RightData t c xs ys P Q f g) : Outside P Q (c f) :=
  ⟨h.startL ((h.cover _).resolve_right h.outerL.1),h.outerL.2⟩

theorem OrderedArms.leftOut (h : OrderedArms t c xs ys P Q f g) : Outside P Q (c f) :=
  h.data.leftOut

theorem RightData.rightOut (h : RightData t c xs ys P Q f g) : Outside P Q (c g) :=
  ⟨h.outerR.2,h.offR.start ((h.cover _).resolve_left h.outerR.1)⟩

theorem OrderedArms.rightOut (h : OrderedArms t c xs ys P Q f g) : Outside P Q (c g) :=
  h.data.rightOut

theorem RightData.sharedFree (h : RightData t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) : FreeGroup (Shared xs ys) c P Q := by
  refine ⟨fun i s => ⟨h.startL s.1,h.offR.start s.2⟩,?_⟩
  intro i si j lt no
  have top := small i si
  have fg := h.order
  by_cases vx : Visits xs j
  · exact .inr (Classical.byContradiction (fun ne => by
      have := h.firstL j ⟨fun vy => no ⟨vx,vy⟩,ne⟩
      omega))
  · exact .inl (Classical.byContradiction (fun ne => by
      have := h.firstR j ⟨vx,ne⟩
      omega))

theorem OrderedArms.sharedFree (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) : FreeGroup (Shared xs ys) c P Q :=
  h.data.sharedFree small

theorem RightData.prepare (h : RightData t c xs ys P Q f g)
    (us : List (Move n 5)) (gath : Gather (Shared xs ys) c P Q (c f) us)
    {J : Fin 5} (out : Outside P Q J) (ji : J ≠ c f) (jt : J ≠ c g) :
    Legal (run c us) (g,J) := by
  have held := gath.fixed (i := g) (fun s => h.outerR.1 s.1)
  simp only [Legal,held]
  refine ⟨jt.symm,?_⟩
  intro i lt
  have dis := h.separate
  by_cases si : Shared xs ys i
  · rw [gath.finish _ si]; exact ⟨dis,ji.symm⟩
  rw [gath.fixed si]
  by_cases vx : Visits xs i
  · have ny : ¬Visits ys i := fun vy => si ⟨vx,vy⟩
    by_cases eq : c i = Q
    · rw [eq]; exact ⟨h.rightOut.2.symm,out.2.symm⟩
    · rw [h.early i lt ⟨ny,eq⟩]; exact ⟨dis,ji.symm⟩
  · have eq : c i = P := Classical.byContradiction (fun ne => by
      have := h.firstR i ⟨vx,ne⟩
      omega)
    rw [eq]; exact ⟨h.rightOut.1.symm,out.1.symm⟩

theorem OrderedArms.prepare (h : OrderedArms t c xs ys P Q f g)
    (us : List (Move n 5)) (gath : Gather (Shared xs ys) c P Q (c f) us)
    {J : Fin 5} (out : Outside P Q J) (ji : J ≠ c f) (jt : J ≠ c g) :
    Legal (run c us) (g,J) :=
  h.data.prepare us gath out ji jt

theorem Avoids.reverse {w : Word p} {A : Fin p} (off : Avoids A w) : Avoids A w.reverse :=
  fun e he => off e (List.mem_reverse.mp he)

theorem Avoids.append {u v : Word p} {A : Fin p} (x : Avoids A u) (y : Avoids A v) :
    Avoids A (u++v) := fun e he => (List.mem_append.mp he).elim (x e) (y e)

theorem Avoids.single {A B C : Fin p} (x : A ≠ C) (y : B ≠ C) :
    Avoids C [edge A B] := by
  intro e he
  rw [List.mem_singleton.mp he]
  unfold edge; split
  · exact ⟨x,y⟩
  · exact ⟨y,x⟩

/-- Play the extra bottom edge, undo the gathering, then play the real
left path. Only this last part contributes letters to the replay. -/
theorem OrderedArms.bonus (h : OrderedArms t c xs ys P Q f g)
    (us : List (Move n 5)) (gath : Gather (Shared xs ys) c P Q (c f) us)
    (short : us.length < 2^(t+2)) :
    Score (2^(t+1)) (word c xs) (2*2^(t+1)*(count (Visits xs)+1))
      (freeCharge t + (us.length+1)) := by
  obtain ⟨J,out,ji,jt⟩ := thirdOutside P Q (c f) (c g)
  have step := h.prepare us gath out ji jt
  obtain ⟨back,restore⟩ := undo _ _ step
  obtain ⟨vs,lv,endV,letters,seen⟩ := backwards _ _ gath.legal
  let a : Move n 5 := (g,run c us g)
  let b := place (run c us) g J
  have restore' : place b a.1 a.2 = run c us := restore
  have leg : LegalPath b (a :: (vs++xs)) :=
    ⟨back,by rw [restore']; exact (legalPath_append ..).mpr ⟨lv,by rw [endV]; exact h.left⟩⟩
  have countAll : count (Visits (a::(vs++xs))) = count (Visits xs)+1 := by
    rw [← count_one g,← count_add (fun i (vi : Visits xs i) (eq : i = g) => h.outerR.1 (eq ▸ vi))]
    apply count_congr
    intro i
    rw [visits_cons,visits_append,seen]
    change g = i ∨ Visits us i ∨ Visits xs i ↔ Visits xs i ∨ i = g
    have subset : Visits us i → Visits xs i := by
      rintro ⟨d,hd,rfl⟩
      exact (gath.moves d hd).1.1
    exact ⟨fun v => v.elim (fun e => .inr e.symm) (fun w => .inl (w.elim subset id)),
      fun v => v.elim (fun u => .inr (.inr u)) (fun e => .inl e.symm)⟩
  have aug := active _ _ leg
  rw [countAll,word,restore',word_append,endV,letters] at aug
  have held : run c us g = c g := gath.fixed (fun s => h.outerR.1 s.1)
  have e : edge (b a.1) a.2 = edge J (c g) := by simp [a,b,place,held]
  rw [e] at aug
  obtain ⟨x,y⟩ := gath.clean (fun i s => ⟨h.offL.start s.1,h.offR.start s.2⟩)
  have off := ((Avoids.single out.1 h.rightOut.1).append x.reverse).append h.offL
  have price := prefixedFive t (a := edge J (c g)) (U := (word c us).reverse)
    aug (active c xs h.left) h.ne off y.reverse (by simpa)
  simpa only [List.length_cons,List.length_reverse,length_word] using price

end Hanoi.Replay

end ModHanoiReplayGather

section ModHanoiReplayBalance

/-! The remaining single-arm estimate for five pegs. -/
namespace Hanoi.Replay
open Essential

variable {n t a y H : Nat} {c : Board n 5} {xs ys : List (Move n 5)}
  {P Q : Fin 5} {f g : Fin n} {U V : Word 5}

/-- Right-hand price with H letters of preparation to be repaid.
This form uses naturals even at y = 0. -/
def Repay (t y H : Nat) (V : Word 5) : Prop :=
  Score (2^(t+1)) V (2*2^(t+1)*y + H + 1) (towerCharge t + 2*2^(t+1))

theorem Strong.repay (full : Strong t y V) (short : H < 2^(t+2)) : Repay t y H V := by
  rw [Nat.pow_succ 2 (t+1),Nat.mul_comm] at short
  exact Score.weaken full (by omega)

theorem balance (left : Score (2^(t+1)) U (2*2^(t+1)*(a+1)) (freeCharge t + (H+1)))
    (right : Repay t y H V) (size : a+y=n) : Paid t n U V := by
  apply pair_of_scores left right
  rw [← size,Nat.mul_add _ a y,Nat.mul_add _ a 1,Nat.mul_one]
  have := charge_sum t
  omega

/-- The gathering cost may be minimized independently of the replay.
All disks outside the shared set remain present in this definition. -/
def GatheringCost (c : Board n 5) (xs ys : List (Move n 5)) (P Q I : Fin 5) (H : Nat) : Prop :=
  (∃ us, Gather (Shared xs ys) c P Q I us ∧ us.length = H) ∧
    ∀ vs, Gather (Shared xs ys) c P Q I vs → H ≤ vs.length

theorem RightData.shortest (h : RightData t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) :
    ∃ H, GatheringCost c xs ys P Q (c f) H ∧ H < 2^(count (Shared xs ys)) := by
  obtain ⟨us,gath,bound⟩ := gather_bound (h.sharedFree small) h.leftOut
  have ex : ∃ k, ∃ vs, Gather (Shared xs ys) c P Q (c f) vs ∧ vs.length = k :=
    ⟨_,us,gath,rfl⟩
  obtain ⟨H,best,least⟩ := least_witness ex
  exact ⟨H,⟨best,fun vs p => least _ ⟨vs,p,rfl⟩⟩,Nat.lt_of_le_of_lt (least _ ⟨us,gath,rfl⟩) bound⟩

theorem OrderedArms.shortest (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) :
    ∃ H, GatheringCost c xs ys P Q (c f) H ∧ H < 2^(count (Shared xs ys)) :=
  h.data.shortest small

theorem OrderedArms.close (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f)
    (price : ∀ H, GatheringCost c xs ys P Q (c f) H → H < 2^(count (Shared xs ys)) →
      Repay t (count (fun i => ¬Visits xs i)) H (word c ys)) :
    Paid t n (word c xs) (word c ys) := by
  obtain ⟨H,gath,short⟩ := h.shortest small
  have pr := price H gath short
  obtain ⟨us,path,rfl⟩ := gath.1
  have bound : us.length < 2^(t+2) := Nat.lt_of_lt_of_le short
    (Nat.pow_le_pow_right (by decide) h.sizes.few)
  exact balance (h.bonus us path bound) pr (count_compl (Visits xs))

/-- A right arm may be paid at its full tower price when there is a
large shared disk. Otherwise the smaller price needs only cover a
shortest gathering of the shared disks. -/
def RightPrice : Prop :=
  ∀ {t n : Nat} {c : Board n 5} {xs ys : List (Move n 5)} {P Q : Fin 5} {f g : Fin n},
    OrderedArms t c xs ys P Q f g →
    ((∃ i, Shared xs ys i ∧ f < i) →
      Strong t (count (fun i => ¬Visits xs i)) (word c ys)) ∧
    ((∀ i, Shared xs ys i → i < f) →
      ∀ H, GatheringCost c xs ys P Q (c f) H → H < 2^(count (Shared xs ys)) →
        Repay t (count (fun i => ¬Visits xs i)) H (word c ys))

theorem RightPrice.sufficesForQ (proof : RightPrice) : QFive := by
  apply OrderedFive.sufficesForQ
  intro t n c xs ys P Q f g h
  by_cases big : ∃ i, Shared xs ys i ∧ f < i
  · exact .combine (h.toArms.leftFree t) ((proof h).1 big) (Nat.le_of_eq (count_compl _).symm)
  · have small (i) (si : Shared xs ys i) : i < f := by
      have ne : i ≠ f := fun e => h.outerL.1 (e ▸ si.2)
      exact Nat.lt_of_not_ge (fun ge => big ⟨i,si,by omega⟩)
    exact h.close small ((proof h).2 small)

theorem RightPrice.frame_stewart (proof : RightPrice) (n : Nat) :
    TowerLowerBound n 5 (frameFive n) ∧
    ∀ a b : Fin 5, Reach (n := n) (fun _ => a) (fun _ => b) (frameFive n) :=
  QFive.frame_stewart (sufficesForQ proof) n

end Hanoi.Replay

end ModHanoiReplayBalance

section ModHanoiReplayRecover

/-! Charging the gathering on the right arm. A missing smallest disk
can be reinserted with at most one move per retained letter and one
final move. -/
namespace Hanoi.Replay
open Essential

variable {n p : Nat} {S B : Fin n → Prop} {P Q I : Fin 5} {c d : Board n 5}
  {xs : List (Move n 5)}


theorem work_append (S : Fin n → Prop) (xs ys : List (Move n p)) :
    work S (xs++ys) = work S xs + work S ys := by
  simp [work]

theorem work_mono {A C : Fin n → Prop} (sub : ∀ i, A i → C i) (ms : List (Move n p)) :
    work A ms ≤ work C ms := by
  classical
  induction ms with
  | nil => exact Nat.le_refl _
  | cons a ms ih =>
    by_cases h : A a.1
    · simpa [work,List.countP_cons,h,sub _ h] using ih
    · by_cases m : C a.1 <;> simp [work,h,m] at ih ⊢ <;> omega

structure InitialPart (B S : Fin n → Prop) : Prop where
  sub : ∀ i, B i → S i
  low : ∀ i, B i → ∀ j, S j → ¬B j → i < j

theorem InitialPart.free (init : InitialPart B S) (h : FreeGroup S c P Q) : FreeGroup B c P Q := by
  refine ⟨fun i hB => h.out _ (init.sub i hB),?_⟩
  intro i hi j lt no
  exact h.smaller _ (init.sub i hi) _ lt (fun s => by have := init.low i hi j s no; omega)

def Remainder (S B : Fin n → Prop) (i : Fin n) := S i ∧ ¬B i

theorem shadow_gather (first : InitialPart B S) (target : Outside P Q I)
    (path : LegalPath c xs)
    (avoids : ∀ i, Remainder S B i → ∀ A, AtPeg c xs i A → Outside P Q A)
    (finish : ∀ i, Remainder S B i → run c xs i = I)
    (free : FreeGroup S d P Q) (matchPos : ∀ i, Remainder S B i → d i = c i) :
    ∃ ys, Gather S d P Q I ys ∧ ys.length+1 ≤ 2^(count B)*(work (Remainder S B) xs+1) := by
  classical
  induction xs generalizing c d with
  | nil =>
    obtain ⟨ys,hy,len⟩ := gather_bound (first.free free) target
    refine ⟨ys,⟨hy.legal,fun a ha => ⟨first.sub _ (hy.moves a ha).1,(hy.moves a ha).2⟩,?_⟩,?_⟩
    · intro i hi
      by_cases hb : B i
      · exact hy.finish _ hb
      · rw [hy.fixed hb,matchPos _ ⟨hi,hb⟩]; exact finish _ ⟨hi,hb⟩
    · simpa [work] using! len
  | cons a xs ih =>
    have tail (i) (hi : Remainder S B i) (A) (v : AtPeg (place c a.1 a.2) xs i A) :
        Outside P Q A := avoids i hi _ (AtPeg.suffix (xs := [a]) (c := c) v)
    by_cases keep : Remainder S B a.1
    · have dst := tail _ keep a.2 ⟨[],xs,rfl,by simp [run,place]⟩
      obtain ⟨R,orr,rs,rt⟩ := thirdOutside P Q (c a.1) a.2
      obtain ⟨us,hu,len⟩ := gather_bound (first.free free) orr
      have ok (i) (hi : Remainder S B i) : run d us i = c i :=
        (hu.fixed hi.2).trans (matchPos i hi)
      have step : Legal (run d us) a := by
        rw [Legal,ok _ keep]
        refine ⟨path.1.1,?_⟩
        intro i hi
        by_cases hb : B i
        · rw [hu.finish i hb]; exact ⟨rs,rt⟩
        by_cases hs : S i
        · rw [ok _ ⟨hs,hb⟩]; exact path.1.2 i hi
        have outside := free.smaller _ keep.1 i hi hs
        have src : Outside P Q (c a.1) := matchPos _ keep ▸ free.out _ keep.1
        rw [hu.fixed hb]
        unfold Outside at src dst
        omega
      let pre := us++[a]
      have moves (b) (m : b ∈ pre) : S b.1 ∧ Outside P Q b.2 := by
        rcases List.mem_append.mp m with v | v
        · exact ⟨first.sub _ (hu.moves _ v).1,(hu.moves _ v).2⟩
        · rw [List.mem_singleton.mp v]; exact ⟨keep.1,dst⟩
      have post (i) (hi : Remainder S B i) : run d pre i = place c a.1 a.2 i := by
        simp only [pre,run_append,run,place,ok i hi]
      obtain ⟨ys,hy,pay⟩ := ih path.2 tail finish (free.after moves) post
      refine ⟨pre++ys,⟨(legalPath_append ..).mpr ⟨?_,hy.legal⟩,?_,?_⟩,?_⟩
      · exact (legalPath_append ..).mpr ⟨hu.legal,step,trivial⟩
      · intro b m
        exact (List.mem_append.mp m).elim (moves b) (hy.moves b)
      · rw [run_append]; exact hy.finish
      · simp only [pre,List.length_append,List.length_cons,List.length_nil]
        have add : work (Remainder S B) (a::xs) = work (Remainder S B) xs + 1 := by
          simp [work,keep]
        rw [add,Nat.mul_add _ _ 1,Nat.mul_one]
        omega
    · have eq (i) (hi : Remainder S B i) : d i = place c a.1 a.2 i := by
        have ne : i ≠ a.1 := fun e => keep (e ▸ hi)
        simp [place,ne,matchPos i hi]
      have rest := ih path.2 tail finish free eq
      simpa [work,List.countP_cons,keep] using rest

theorem Avoids.stays {c : Board n p} {xs : List (Move n p)} {P : Fin p}
    (off : Avoids P (word c xs)) {i : Fin n} (start : c i ≠ P) : ¬AtPeg c xs i P := by
  rintro ⟨us,vs,rfl,atP⟩
  rw [word_append] at off
  have clear := off.sub (List.sublist_append_left ..)
  clear off
  induction us generalizing c with
  | nil => exact start atP
  | cons a us ih =>
    rw [word] at clear
    apply ih _ atP clear.step.2
    by_cases e : i = a.1
    · simpa [place,e] using clear.step.1.2
    · simpa [place,e] using start

variable {ys us vs : List (Move n 5)} {f g : Fin n} {t H : Nat}

def Qualifies (c : Board n 5) (us : List (Move n 5)) (P I : Fin 5) (i : Fin n) :=
  AtPeg c us i P ∨ run c us i ≠ I

/-- Select up to two additional disks. With one qualifying disk, an
additional smaller disk on I is also eligible. -/
structure Eligible (B S : Fin n → Prop) (c : Board n 5) (us : List (Move n 5))
    (P I : Fin 5) : Prop where
  sub : ∀ i, B i → S i
  size : count B ≤ 2
  good : ∀ i, B i → Qualifies c us P I i ∨
    ∃ j, B j ∧ i < j ∧ Qualifies c us P I j

theorem RightData.gatherCost_bound (h : RightData t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) (cut : ys = us++vs)
    (cost : GatheringCost c xs ys P Q (c f) H)
    (first : InitialPart B (Shared xs ys))
    (rest : ∀ i, Remainder (Shared xs ys) B i → ¬ Qualifies c us P (c f) i) :
    H+1 ≤ 2^(count B)*(work (Remainder (Shared xs ys) B) ys+1) := by
  have off := h.offR
  rw [cut,word_append] at off
  have keep := off.sub (List.sublist_append_left ..)
  have legal := h.right
  rw [cut] at legal
  have avoid (i) (hi : Remainder (Shared xs ys) B i) (A) (v : AtPeg c us i A) :
      Outside P Q A := by
    refine ⟨fun eq => rest i hi (.inl (eq ▸ v)),fun eq => ?_⟩
    exact keep.stays (h.offR.start hi.1.2) (eq ▸ v)
  have finish (i) (hi : Remainder (Shared xs ys) B i) : run c us i = c f :=
    Classical.byContradiction (fun ne => rest i hi (.inr ne))
  obtain ⟨zs,hz,pay⟩ := shadow_gather first h.leftOut ((legalPath_append ..).mp legal).1
    avoid finish (h.sharedFree small) (fun _ _ => rfl)
  have bound := cost.2 _ hz
  apply Nat.le_trans (Nat.le_trans (Nat.add_le_add_right bound 1) pay)
  apply Nat.mul_le_mul_left
  have l : work (Remainder (Shared xs ys) B) us ≤ work (Remainder (Shared xs ys) B) ys := by
    generalize Remainder (Shared xs ys) B = C
    rw [cut,work_append]; omega
  omega

theorem GatherCost_bound (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) (cut : ys = us++vs)
    (cost : GatheringCost c xs ys P Q (c f) H)
    (first : InitialPart B (Shared xs ys))
    (rest : ∀ i, Remainder (Shared xs ys) B i → ¬ Qualifies c us P (c f) i) :
    H+1 ≤ 2^(count B)*(work (Remainder (Shared xs ys) B) ys+1) :=
  h.data.gatherCost_bound small cut cost first rest

theorem count_none (n : Nat) : count (fun _ : Fin n => False) = 0 := by
  have e : ranks (fun _ : Fin n => False) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    simp
  rw [count,e]; rfl

theorem count_two {i j : Fin n} (ne : i ≠ j) :
    count (fun d => d = i ∨ d = j) = 2 := by
  rw [count_add (A := fun d => d = i) (B := fun d => d = j)
    (fun _ a b => ne (a.symm.trans b)),count_one,count_one]

/-- At any observation the gathering bill is covered by at most two
additional disks and the moves of the remaining shared disks. -/
theorem RightData.recover (h : RightData t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) (cut : ys = us++vs)
    (cost : GatheringCost c xs ys P Q (c f) H) (short : H < 2^(count (Shared xs ys))) :
    ∃ B, Eligible B (Shared xs ys) c us P (c f) ∧
      H ≤ 2^(t+1)*count B + work (Remainder (Shared xs ys) B) ys := by
  let S := Shared xs ys
  let C := Qualifies c us P (c f)
  have cap : H < 2^(t+1)*2 := by
    rw [← Nat.pow_succ]
    exact Nat.lt_of_lt_of_le short (Nat.pow_le_pow_right (by decide) h.few)
  by_cases ex : ∃ i, S i ∧ C i
  · obtain ⟨i,si,ci⟩ := ex
    by_cases second : ∃ j, S j ∧ i ≠ j ∧ (C j ∨ j < i)
    · obtain ⟨j,sj,ne,cj⟩ := second
      refine ⟨fun d => d = i ∨ d = j,⟨?_,by rw [count_two ne]; exact Nat.le_refl _,?_⟩,?_⟩
      · rintro d (rfl|rfl)
        · exact si
        · exact sj
      · rintro d (rfl|rfl)
        · exact .inl ci
        · exact cj.elim Or.inl (fun lt => .inr ⟨i,.inl rfl,lt,ci⟩)
      · rw [count_two ne]; omega
    · let B := fun d => d = i
      have first : InitialPart B S := by
        refine ⟨fun d e => (show d=i from e).symm ▸ si,?_⟩
        intro d hd j sj nj
        change d = i at hd
        change j ≠ i at nj
        exact Nat.lt_of_not_ge (fun ge => second ⟨j,sj,nj.symm,.inr (by omega)⟩)
      have rest (j) (hj : Remainder S B j) : ¬ C j :=
        fun q => second ⟨j,hj.1,Ne.symm hj.2,.inl q⟩
      have bound := h.gatherCost_bound small cut cost first rest
      have one : count B = 1 := count_one i
      refine ⟨B,⟨first.sub,by omega,?_⟩,?_⟩
      · intro d eq; change d=i at eq; subst d; exact .inl ci
      · rw [one,Nat.pow_one] at bound
        rw [one,Nat.mul_one]; omega
  · let B := fun _ : Fin n => False
    have first : InitialPart B S :=
      ⟨fun _ e => False.elim e,fun _ e => False.elim e⟩
    have rest (j) (hj : Remainder S B j) : ¬ C j :=
      fun q => ex ⟨j,hj.1,q⟩
    have bound := h.gatherCost_bound small cut cost first rest
    have zero : count B = 0 := count_none n
    refine ⟨B,⟨first.sub,by omega,fun _ e => False.elim e⟩,?_⟩
    rw [zero,Nat.pow_zero,Nat.one_mul] at bound
    omega

theorem recover (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) (cut : ys = us++vs)
    (cost : GatheringCost c xs ys P Q (c f) H) (short : H < 2^(count (Shared xs ys))) :
    ∃ B, Eligible B (Shared xs ys) c us P (c f) ∧
      H ≤ 2^(t+1)*count B + work (Remainder (Shared xs ys) B) ys :=
  h.data.recover small cut cost short

/-- An estimate with the additional disks and omitted moves is enough
for every gathering cost. -/
theorem repay_of_selected (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) (cut : ys = us++vs)
    (cost : GatheringCost c xs ys P Q (c f) H) (short : H < 2^(count (Shared xs ys)))
    (price : ∀ B, Eligible B (Shared xs ys) c us P (c f) →
      Repay t (count (fun i => ¬Visits xs i))
        (2^(t+1)*count B + work (Remainder (Shared xs ys) B) ys) (word c ys)) :
    Repay t (count (fun i => ¬Visits xs i)) H (word c ys) := by
  obtain ⟨B,ok,bound⟩ := recover h small cut cost short
  exact Score.weaken (price B ok) (by omega)

end Hanoi.Replay

end ModHanoiReplayRecover

section ModHanoiReplayFocus

/-! Focusing on selected ranks, including a distinguished observation
just before a selected move. -/
namespace Hanoi.Replay
open Essential

variable {n p k : Nat} {c : Board n p} {xs ys : List (Move n p)}
  {f : Fin k → Fin n} {S : Fin n → Prop}

theorem work_split {A B : Fin n → Prop}
    (apart : ∀ i, A i → B i → False) (all : ∀ i, Visits xs i → A i ∨ B i) :
    work A xs + work B xs = xs.length := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h := ih (fun i v => all i ((visits_cons ..).mpr (.inr v)))
    have some := all a.1 ⟨a,List.mem_cons_self,rfl⟩
    have no := apart a.1
    by_cases u : A a.1 <;> by_cases v : B a.1 <;>
      simp [work,u,v] at h no some ⊢ <;> omega

theorem count_focus {A B : Fin n → Prop} (inside : ∀ i, B i → A i) :
    count (B ∘ (ranks A).get) = count B := by
  classical
  have map : (List.finRange (ranks A).length).map (ranks A).get = ranks A := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  have eq : ((ranks A).filter (fun i => decide (B i))) = ranks B := by
    unfold ranks
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases b : B i
    · simp [b,inside _ b]
    · simp [b]
  have e := congrArg List.length eq
  rw [← map,List.filter_map,List.length_map] at e
  simpa [count,ranks,Function.comp_def] using! e

theorem members (A : Fin n → Prop) (i : Fin n) :
    A i ↔ ∃ j, (ranks A).get j = i := mem_ranks.symm.trans List.mem_iff_get

theorem firstHigh (r : Nat) (xs : List (Move n p)) (hit : ∃ i : Fin n, r ≤ i.val ∧ Visits xs i) :
    ∃ us a vs, xs = us++a::vs ∧ r ≤ a.1.val ∧
      ∀ i : Fin n, r ≤ i.val → ¬Visits us i := by
  induction xs with
  | nil => simp [Visits] at hit
  | cons a xs ih =>
    by_cases hi : r ≤ a.1.val
    · exact ⟨[],a,xs,rfl,hi,by simp [Visits]⟩
    obtain ⟨i,ge,vi⟩ := hit
    have v := ((visits_cons ..).mp vi).resolve_left (fun eq => hi (eq.symm ▸ ge))
    obtain ⟨us,b,vs,eq,gb,off⟩ := ih ⟨_,ge,v⟩
    refine ⟨a::us,b,vs,by simp [eq],gb,?_⟩
    intro j hj see
    have e := ((visits_cons ..).mp see).resolve_right (off j hj)
    exact hi (e.symm ▸ hj)

theorem high_nil {r : Nat} (none : high r c xs = []) (i : Fin n) (ge : r ≤ i.val) :
    ¬Visits xs i := by
  induction xs generalizing c with
  | nil => simp [Visits]
  | cons a xs ih =>
    simp only [high] at none
    split at none
    · intro v
      have eq := ((visits_cons ..).mp v).resolve_right (ih none)
      omega
    · contradiction

structure Focus (S : Fin n → Prop) (f : Fin k → Fin n) (c : Board n p)
    (xs : List (Move n p)) (zs : List (Move k p)) : Prop where
  legal : LegalPath (c ∘ f) zs
  last : run (c ∘ f) zs = run c xs ∘ f
  letters : (word (c ∘ f) zs).Sublist (word c xs)
  hit : ∀ i, Visits xs (f i) → Visits zs i
  obs : ∀ i A, AtPeg c xs (f i) A ↔ AtPeg (c ∘ f) zs i A
  len : zs.length = work S xs
  upper : ∀ r s, (∀ i : Fin k, s ≤ i.val → r ≤ (f i).val) →
        (high s (c ∘ f) zs).Sublist (high r c xs)

theorem focus (ord : ∀ i j, i < j → f i < f j) (mem : ∀ i, S i ↔ ∃ j, f j = i)
    (leg : LegalPath c xs) : ∃ zs, Focus S f c xs zs := by
  obtain ⟨zs,lz,last,w,v,_,obs,pay,hi⟩ := select_full f ord c xs leg
  exact ⟨zs,lz,last,w,v,obs,pay S mem,hi⟩

theorem focusRanks (S : Fin n → Prop) (leg : LegalPath c xs) :
    ∃ zs, Focus S (ranks S).get c xs zs :=
  focus (order_get _ (ranks_sorted S)) (members S) leg

variable {us vs : List (Move k p)}

theorem Focus.append (u : Focus S f c xs us) (v : Focus S f (run c xs) ys vs) :
    Focus S f c (xs++ys) (us++vs) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (legalPath_append ..).mpr ⟨u.legal,by rw [u.last]; exact v.legal⟩
  · rw [run_append,run_append,u.last,v.last]
  · rw [word_append,word_append,u.last]
    exact u.letters.append v.letters
  · intro i seen
    rw [visits_append] at seen ⊢
    exact seen.imp (u.hit _) (v.hit _)
  · intro i A
    constructor
    · intro seen
      rcases seen.split with a | b
      · exact ((u.obs i A).mp a).front _
      · apply AtPeg.suffix
        rw [u.last]; exact (v.obs i A).mp b
    · intro seen
      rcases seen.split with a | b
      · exact ((u.obs i A).mpr a).front _
      · rw [u.last] at b
        exact ((v.obs i A).mpr b).suffix
  · rw [List.length_append,work_append,u.len,v.len]
  · intro r s h
    rw [high_append,high_append,u.last]
    exact (u.upper r s h).append (v.upper r s h)

theorem focus_step {a : Move n p} (ord : ∀ i j, i < j → f i < f j)
    (mem : ∀ i, S i ↔ ∃ j, f j = i) (leg : LegalPath c [a]) (keep : S a.1) :
    ∃ b, f b.1 = a.1 ∧ Focus S f c [a] [b] := by
  classical
  obtain ⟨bs,h⟩ := focus ord mem leg
  have len := h.len
  simp [work,keep] at len
  obtain ⟨i,hi⟩ := (mem _).mp keep
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
  have hit := h.hit i ⟨a,List.mem_cons_self,hi.symm⟩
  have eq : b.1 = i := by simpa [Visits] using hit
  exact ⟨b,by rw [eq,hi],h⟩

theorem focusAt {a : Move n p} (ord : ∀ i j, i < j → f i < f j)
    (mem : ∀ i, S i ↔ ∃ j, f j = i) (leg : LegalPath c (xs++a::ys)) (keep : S a.1) :
    ∃ us b vs, f b.1 = a.1 ∧ Focus S f c xs us ∧
      Focus S f c (xs++a::ys) (us++b::vs) := by
  have ⟨lx,lr⟩ := (legalPath_append ..).mp leg
  obtain ⟨us,u⟩ := focus ord mem lx
  obtain ⟨b,eq,step⟩ := focus_step (a := a) (c := run c xs) ord mem ⟨lr.1,trivial⟩ keep
  obtain ⟨vs,v⟩ := focus ord mem lr.2
  exact ⟨us,b,vs,eq,u,u.append (step.append v)⟩

theorem rankCut (S : Fin n → Prop) (r : Nat)
    (ex : ∃ i : Fin n, S i ∧ r ≤ i.val) :
    ∃ s, s < (ranks S).length ∧ ∀ i : Fin (ranks S).length,
      s ≤ i.val ↔ r ≤ ((ranks S).get i).val := by
  obtain ⟨j,hj,ge⟩ := ex
  obtain ⟨k,rfl⟩ := (members S j).mp hj
  have pos : ∃ t, ∃ i : Fin (ranks S).length, t = i.val ∧ r ≤ ((ranks S).get i).val :=
    ⟨_,k,rfl,ge⟩
  obtain ⟨_,⟨i,rfl,h⟩,least⟩ := least_witness pos
  refine ⟨_,i.isLt,fun a => ⟨?_,fun ha => least _ ⟨a,rfl,ha⟩⟩⟩
  intro le
  by_cases same : i = a
  · subst a; exact h
  have e := order_get _ (ranks_sorted S) i a (by omega)
  omega

end Hanoi.Replay

end ModHanoiReplayFocus

section ModHanoiReplayMixed

/-! Single-arm goal with three pegs available to the high disks and
four pegs available to all disks. The unused fifth peg is retained
so all words still use their original names. -/
namespace Hanoi.Replay
open Essential

variable {m n t r : Nat} {c : Board n 5} {xs ys us vs : List (Move n 5)}
  {P Q I : Fin 5} {B S : Fin n → Prop} {f g : Fin n}

def FirstEvent (c : Board n 5) (ys : List (Move n 5)) (r : Nat)
    (B : Fin n → Prop) (P I : Fin 5) :=
  ∃ us a vs, ys = us++a::vs ∧ r ≤ a.1.val ∧ high r c us = [] ∧
    Eligible B (fun _ => True) c us P I

structure Mixed (c : Board n 5) (ys : List (Move n 5)) (r : Nat)
    (B : Fin n → Prop) (P Q I : Fin 5) : Prop where
  ne : P ≠ Q
  out : Outside P Q I
  legal : LegalPath c ys
  all : ∀ i, Visits ys i
  off : Avoids Q (word c ys)
  locked : Avoids I (high r c ys)
  tower : ∀ i : Fin n, i.val < r → ¬B i → c i = P
  low : ∀ i : Fin n, B i → i.val < r
  extraAway : ∀ i, B i → c i ≠ P
  event : FirstEvent c ys r B P I

def credit (t b : Nat) := min (2^(t+1)*b) (2^(t+2)-1)

def MixedPrice : Prop :=
  ∀ {n r : Nat} {c : Board n 5} {ys : List (Move n 5)} {B : Fin n → Prop} {P Q I : Fin 5},
    Mixed c ys r B P Q I → ∀ t : Nat, Repay t (n-count B) (credit t (count B)) (word c ys)

theorem first_empty (big : r < n) (all : ∀ i, Visits ys i) :
    FirstEvent c ys r (fun _ => False) P I := by
  obtain ⟨us,a,vs,eq,ge,off⟩ := firstHigh r ys ⟨⟨r,big⟩,Nat.le_refl _,all _⟩
  exact ⟨us,a,vs,eq,ge,high_idle _ _ _ off,fun _ _ => trivial,
    by rw [count_none]; omega,fun _ bad => False.elim bad⟩

theorem RightData.onP (h : RightData t c xs ys P Q f g) (i : Fin n)
    (lo : i.val < f.val) (right : ¬ Visits xs i) : c i = P := by
  apply Classical.byContradiction
  intro ne
  have := h.firstR i ⟨right,ne⟩
  have := h.order
  omega

theorem OrderedArms.onP (h : OrderedArms t c xs ys P Q f g) (i : Fin n)
    (lo : i.val < f.val) (right : ¬ Visits xs i) : c i = P :=
  h.data.onP i lo right

theorem Focus.eligible {zs : List (Move (ranks S).length 5)} {X : Fin n → Prop}
    (u : Focus S (ranks S).get c us zs) (inside : ∀ i, B i → S i)
    (eligible : Eligible B X c us P I) :
    Eligible (B ∘ (ranks S).get) (fun _ => True) (c ∘ (ranks S).get) zs P I := by
  let F := (ranks S).get
  have ord := order_get _ (ranks_sorted S)
  have qual (i) (q : Qualifies c us P I (F i)) : Qualifies (c ∘ F) zs P I i := by
    rcases q with seen | neq
    · exact .inl ((u.obs i P).mp seen)
    · right; rw [u.last]; exact neq
  refine ⟨fun _ _ => trivial,by rw [count_focus inside]; exact eligible.size,?_⟩
  intro i bi
  rcases eligible.good (F i) bi with q | ⟨j,bj,lt,q⟩
  · exact .inl (qual i q)
  · obtain ⟨k,rfl⟩ := (members S _).mp (inside j bj)
    refine .inr ⟨k,bj,?_,qual k q⟩
    have le := ord k i
    unfold F at lt
    by_cases e : i = k
    · subst k; omega
    · omega

/-- Add one shared disk above f and omit every other shared disk. -/
theorem MixedPrice.large_right (proof : MixedPrice) (h : RightData t c xs ys P Q f g)
    (big : ∃ i, Shared xs ys i ∧ f < i) :
    Strong t (count (fun i => ¬Visits xs i)) (word c ys) := by
  obtain ⟨i,si,fi⟩ := big
  let S := fun j => ¬Visits xs j ∨ j = i
  have sz : (ranks S).length = count (fun j => ¬Visits xs j)+1 := by
    change count S = _
    rw [← count_one i]
    exact count_add (fun j miss eq => miss ((show j=i from eq).symm ▸ si.1))
  obtain ⟨zs,z⟩ := focusRanks S h.right
  obtain ⟨r,hr,cut⟩ := rankCut S f.val ⟨i,.inr rfl,by omega⟩
  have all (j) : Visits zs j := by
    have mem : S ((ranks S).get j) := (members _ _).mpr ⟨j,rfl⟩
    exact z.hit j (mem.elim (h.cover _).resolve_left (fun eq => eq.symm ▸ si.2))
  have mix : Mixed (c ∘ (ranks S).get) zs r (fun _ => False) P Q (c f) := by
    have off := locked f (Nat.le_refl _) _ _ h.right h.outerL.1
    refine ⟨h.ne,h.leftOut,z.legal,all,h.offR.sub z.letters,
      off.sub (z.upper _ _ (fun j ge => (cut j).mp ge)),?_,fun _ bad => False.elim bad,fun _ bad => False.elim bad,
      first_empty hr all⟩
    intro j lo _
    have lt := Nat.lt_of_not_le (mt (cut j).mpr (Nat.not_le_of_lt lo))
    have mem : S ((ranks S).get j) := (members _ _).mpr ⟨j,rfl⟩
    exact h.onP _ lt (mem.resolve_right (fun e => by omega))
  have pay := proof mix t
  rw [count_none,Nat.sub_zero,credit,Nat.mul_zero,Nat.zero_min] at pay
  unfold Repay at pay
  have result := pay.mono z.letters
  rw [sz,Nat.mul_add _ _ 1,Nat.mul_one] at result
  exact result.weaken (by omega)

theorem MixedPrice.large (proof : MixedPrice) (h : OrderedArms t c xs ys P Q f g)
    (big : ∃ i, Shared xs ys i ∧ f < i) :
    Strong t (count (fun i => ¬Visits xs i)) (word c ys) :=
  proof.large_right h.data big

theorem MixedPrice.small_right (proof : MixedPrice) (h : RightData t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f)
    (H : Nat) (cost : GatheringCost c xs ys P Q (c f) H)
    (short : H < 2^(count (Shared xs ys))) :
    Repay t (count (fun i => ¬Visits xs i)) H (word c ys) := by
  have fg := h.order
  obtain ⟨us,a,vs,eq,highA,prior⟩ := firstHigh f.val ys
    ⟨g,by omega,(h.cover g).resolve_left h.outerR.1⟩
  obtain ⟨B,eligible,budget⟩ := h.recover small eq cost short
  let S := fun i => ¬Visits xs i ∨ B i
  let F := (ranks S).get
  have inside (i) (hi : B i) : S i := .inr hi
  have extra (i) (hi : B i) : i < f := small i (eligible.sub _ hi)
  have sz : (ranks S).length = count (fun j => ¬Visits xs j)+count B :=
    count_add (fun i miss bi => miss (eligible.sub i bi).1)
  have keep : S a.1 := by
    left
    intro va
    have vy : Visits ys a.1 := by
      rw [eq,visits_append]; exact .inr ⟨a,List.mem_cons_self,rfl⟩
    have := small _ ⟨va,vy⟩
    omega
  obtain ⟨r,_,cut⟩ := rankCut S f.val ⟨_,keep,highA⟩
  have leg := h.right
  rw [eq] at leg
  obtain ⟨ls,b,rs,head,first,full⟩ := focusAt (order_get _ (ranks_sorted S)) (members S) leg keep
  rw [← eq] at full
  have mix : Mixed (c ∘ F) (ls++b::rs) r (B ∘ F) P Q (c f) := by
    have off := locked f (Nat.le_refl _) _ _ h.right h.outerL.1
    refine ⟨h.ne,h.leftOut,full.legal,?_,h.offR.sub full.letters,
      off.sub (full.upper _ _ (fun j ge => (cut j).mp ge)),?_,?_,
      fun j bj => h.startL (eligible.sub (F j) bj).1,?_⟩
    · intro j
      have mem : S (F j) := (members S _).mpr ⟨j,rfl⟩
      exact full.hit j (mem.elim (h.cover _).resolve_left (fun bi => (eligible.sub _ bi).2))
    · intro j lo notB
      have mem : S (F j) := (members S _).mpr ⟨j,rfl⟩
      exact h.onP _ (Nat.lt_of_not_le (mt (cut j).mpr (Nat.not_le_of_lt lo)))
        (mem.resolve_right notB)
    · intro j bj
      have lt := extra _ bj
      exact Nat.lt_of_not_le (fun ge => (Nat.not_le_of_lt lt) ((cut j).mp ge))
    · refine ⟨ls,b,rs,rfl,(cut b.1).mpr (by rwa [head]),?_,first.eligible inside eligible⟩
      have sub := first.upper f.val r (fun j ge => (cut j).mp ge)
      rw [high_idle _ _ _ prior] at sub
      exact List.sublist_nil.mp sub
  have pay := proof mix t
  unfold F at pay
  rw [count_focus inside] at pay
  have size : (ranks S).length - count B = count (fun j => ¬Visits xs j) := by omega
  rw [size] at pay
  have residues : work S ys + work (Remainder (Shared xs ys) B) ys = ys.length := by
    apply work_split
    · intro i hi r
      exact hi.elim (fun no => no r.1.1) r.2
    · intro i vi
      by_cases b : B i
      · exact .inl (.inr b)
      by_cases v : Visits xs i
      · exact .inr ⟨⟨v,vi⟩,b⟩
      · exact .inl (.inl v)
  have cap : H < 2^(t+2) :=
    Nat.lt_of_lt_of_le short (Nat.pow_le_pow_right (by decide) h.few)
  apply Score.sub pay full.letters
  rw [length_word,length_word,full.len,credit]
  omega

theorem MixedPrice.small (proof : MixedPrice) (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f)
    (H : Nat) (cost : GatheringCost c xs ys P Q (c f) H)
    (short : H < 2^(count (Shared xs ys))) :
    Repay t (count (fun i => ¬Visits xs i)) H (word c ys) :=
  proof.small_right h.data small H cost short

theorem MixedPrice.rightPrice (proof : MixedPrice) : RightPrice := by
  intro t n c xs ys P Q f g h
  exact ⟨proof.large h,proof.small h⟩

theorem MixedPrice.frame_stewart (proof : MixedPrice) (n : Nat) :
    TowerLowerBound n 5 (frameFive n) ∧
    ∀ a b : Fin 5, Reach (n := n) (fun _ => a) (fun _ => b) (frameFive n) :=
  RightPrice.frame_stewart (rightPrice proof) n

end Hanoi.Replay

end ModHanoiReplayMixed

section ModHanoiReplayLine

/-! Combining a four-peg clearing with the price of an upper three-peg
replay. A first upper letter can be unavailable for reinsertion. -/
namespace Hanoi.Replay
open Essential IntervalBound GrosuCut

variable {n p t k s b a : Nat} {P Q I : Fin 5} {W V : Word 5}

theorem threeOnFive (t : Nat) (play : Plays k V) (qi : Q ≠ I)
    (offQ : Avoids Q V) (offI : Avoids I V) :
    Score (2^(t+1)) V (2*2^(t+1)*k) (2^(t+1)*(t+4)) := by
  have h := freeThreeOff t (play.omit offQ) (offQ.mapOmit offI qi)
  have lift := h.map (liftPeg Q) (fun _ _ => lift_inj _)
  obtain ⟨c,xs,lx,all,rfl⟩ := play
  rw [offQ.restore] at lift
  exact lift

theorem firstOnFive (t : Nat) {e : Edge 5} (play : Plays k (e::V)) (qi : Q ≠ I)
    (offQ : Avoids Q (e::V)) (offI : Avoids I (e::V)) :
    Score (2^(t+1)) V (2*2^(t+1)*k) (2^(t+1)*(t+4)+1) := by
  have h := firstThreeOff t (a := renameEdge (omitPeg Q) e) (W := V.map (renameEdge (omitPeg Q)))
    (play.omit offQ) (offQ.mapOmit offI qi)
  have lift := h.map (liftPeg Q) (fun _ _ => lift_inj _)
  have fix : ((e::V).map (renameEdge (omitPeg Q))).map (renameEdge (liftPeg Q)) = e::V := by
    obtain ⟨c,xs,lx,all,eq⟩ := play
    rw [← eq] at offQ ⊢
    exact offQ.restore
  rw [(List.cons.inj fix).2] at lift
  exact lift

/-- If a low group of size s has at least a ordinary disks, an upper
group of size k can omit d additional disks when another d additional
disks remain in that upper group. -/
theorem line_price {d L : Nat} (hb : b ≤ n) (enough : 2*n ≤ a+s+2*k+b)
    (cleared : 2^(t+1)*a+d ≤ L + 2^(t+1)*(tri (t+1)+1)) :
    2*2^(t+1)*(n-b) + credit t b + 1 + (2^(t+1)*(t+4)+d) ≤
      L + 2^(t+1)*s + 2*2^(t+1)*k + (towerCharge t + 2*2^(t+1)) := by
  have hi := Nat.mul_le_mul_left (2^(t+1)) enough
  have e := congrArg (fun x => 2^(t+1)*x) (Nat.sub_add_cancel hb)
  have cap : credit t b ≤ 2^(t+1)*b := Nat.min_le_left _ _
  rw [towerCharge,tri_succ (t+1)]
  have prod (x : Nat) : 2^(t+1)*(2*x) = 2*(2^(t+1)*x) := by ac_rfl
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one,prod] at e hi cleared ⊢
  omega

theorem reinsertScore {L D : Nat} (hs : s ≤ n) (c : Board n p) (xs : List (Move n p))
    (leg : LegalPath c xs) (all : Covers s xs)
    (score : Score (2^(t+1)) (high s c xs) L D) :
    Score (2^(t+1)) (word c xs) (L+2^(t+1)*s) D := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hs
  subst n
  obtain ⟨j,U,play,sub,pay⟩ := score
  obtain ⟨V,hv,inc,len⟩ := reinsert s _ _ leg all sub play
  exact ⟨_,V,hv,inc,by rw [length_word,Nat.mul_add]; omega⟩

theorem mixed_line {d : Nat} (c : Board n 5) (xs ys : List (Move n 5))
    (leg : LegalPath c (xs++ys)) (hs : s ≤ n) (all : Covers s ys)
    (hb : b ≤ n) (enough : 2*n ≤ a+s+2*k+b)
    (cleared : 2^(t+1)*a+d ≤ xs.length + 2^(t+1)*(tri (t+1)+1))
    (upper : Score (2^(t+1)) (high s (run c xs) ys) (2*2^(t+1)*k) (2^(t+1)*(t+4)+d)) :
    Repay t (n-b) (credit t b) (word c (xs++ys)) := by
  have add := reinsertScore hs _ _ ((legalPath_append ..).mp leg).2 all upper
  rw [word_append]
  apply Score.sub add (List.sublist_append_right ..)
  simp only [List.length_append,length_word]
  have pay := line_price hb enough cleared
  omega

theorem count_lt (hs : s ≤ n) : count (fun i : Fin n => i.val < s) = s := by
  induction s with
  | zero =>
    exact (count_congr (B := fun _ => False) (fun _ => by simp)).trans (count_none n)
  | succ s ih =>
    let j : Fin n := ⟨s,hs⟩
    rw [← count_remove (i := j) (A := fun i => i.val < s+1) (by simp [j])]
    have eq : count (fun i : Fin n => i.val < s+1 ∧ i ≠ j) =
        count (fun i : Fin n => i.val < s) :=
      count_congr (fun i => by simp [Fin.ext_iff,j]; omega)
    rw [eq,ih (by omega)]

theorem count_le (B : Fin n → Prop) : count B ≤ n := by
  have := count_compl B; omega

theorem count_single {A : Fin n → Prop} {i : Fin n} (hi : A i) (only : ∀ j, A j → j = i) :
    count A = 1 := by
  rw [← count_one i]
  exact count_congr (fun j => ⟨only j,fun e => e.symm ▸ hi⟩)

theorem count_zero {A : Fin n → Prop} (none : ∀ i, ¬ A i) : count A = 0 :=
  (count_congr (B := fun _ => False) (fun i => by simp [none i])).trans (count_none _)

theorem count_union_disjoint {A B C : Fin n → Prop} (eq : ∀ i, A i ↔ B i ∨ C i)
    (apart : ∀ i, B i → C i → False) : count A = count B + count C :=
  (count_congr eq).trans (count_add apart)

theorem count_at_least_two {A : Fin n → Prop} {i j : Fin n} (ai : A i) (aj : A j)
    (ne : i ≠ j) : 2 ≤ count A := by
  have pos : 0 < count (fun d => A d ∧ d ≠ j) :=
    List.length_pos_of_mem (mem_ranks.mpr ⟨ai,ne⟩)
  have := count_remove aj
  omega

theorem count_exhausted {A : Fin n → Prop} {i j : Fin n} (hi : A i) (hj : A j)
    (ne : i ≠ j) (small : count A ≤ 2) (d) (hd : A d) : d = i ∨ d = j := by
  by_cases eq : d = j
  · exact .inr eq
  left
  apply Classical.byContradiction
  intro bad
  have two := count_at_least_two (A := fun k => A k ∧ k ≠ j) ⟨hd,eq⟩ ⟨hi,ne⟩ bad
  have := count_remove hj
  omega

def Ordinary (B : Fin n → Prop) (s : Nat) (i : Fin n) := i.val < s ∧ ¬B i

def Retain (B C : Fin n → Prop) (s : Nat) (i : Fin n) := s ≤ i.val ∧ (¬B i ∨ C i)

/-- Dropping an unqualified disk above the low group is affordable
because a larger qualified additional disk is also above that group. -/
theorem retain_size {B C : Fin n → Prop} (hs : s ≤ n)
    (small : count B ≤ 2)
    (good : ∀ i, B i → C i ∨ ∃ j, B j ∧ i < j ∧ C j) :
    2*n ≤ count (Ordinary B s) + s + 2*count (Retain B C s) + count B := by
  let E := fun i : Fin n => i.val < s ∧ B i
  let T := fun i : Fin n => s ≤ i.val ∧ B i
  let D := fun i : Fin n => s ≤ i.val ∧ B i ∧ ¬C i
  have sum := count_union_disjoint (A := B) (B := E) (C := T)
    (fun i => by unfold E T; by_cases b : B i <;> simp [b]; omega)
    (fun i l h => Nat.not_lt_of_ge h.1 l.1)
  have lo := count_union_disjoint (A := fun i : Fin n => i.val < s) (B := Ordinary B s) (C := E)
    (fun i => by unfold Ordinary E; by_cases b : B i <;> simp [b])
    (fun _ l h => l.2 h.2)
  have hi := count_union_disjoint (A := fun i : Fin n => ¬ i.val < s) (B := Retain B C s) (C := D)
    (fun i => by unfold Retain D; by_cases b : B i <;> by_cases c : C i <;> simp [b,c])
    (fun _ l h => l.2.elim (fun ne => ne h.2.1) (fun e => h.2.2 e))
  have total := count_compl (fun i : Fin n => i.val < s)
  have size := count_lt hs
  suffices extra : 2*count D ≤ count T by omega
  by_cases ex : ∃ i, D i
  · obtain ⟨i,ge,bi,bad⟩ := ex
    obtain ⟨j,bj,lt,cj⟩ := (good i bi).resolve_left bad
    have top : T j := ⟨by omega,bj⟩
    have two := count_at_least_two (A := T) ⟨ge,bi⟩ top (by omega)
    have single := count_single (A := D) (i := i) ⟨ge,bi,bad⟩ (by
      intro d hd
      exact (count_exhausted bi bj (by omega) small d hd.2.1).resolve_right
        (fun eq => hd.2.2 (eq.symm ▸ cj)))
    omega
  · rw [count_zero (A := D) (fun i v => ex ⟨i,v⟩)]; omega

open FrameLevels

theorem work_le {A : Fin n → Prop} (xs : List (Move n p)) : work A xs ≤ xs.length :=
  List.countP_le_length

theorem work_gap {A : Fin n → Prop} {xs : List (Move n p)} {i : Fin n}
    (seen : Visits xs i) (no : ¬A i) : work A xs + 1 ≤ xs.length := by
  obtain ⟨m,hm,eq⟩ := seen
  obtain ⟨ls,rs,rfl⟩ := List.append_of_mem hm
  rw [work_append,List.length_append,List.length_cons]
  have u := work_le (A := A) ls
  have v := work_le (A := A) rs
  have skip : work A (m::rs) = work A rs := by simp [work,eq,no]
  omega

theorem off_after {c : Board n 5} {xs : List (Move n 5)} (off : Avoids Q (word c xs))
    (i : Fin n) (ne : c i ≠ Q) : run c xs i ≠ Q :=
  fun eq => off.stays ne ⟨_,[],by simp,eq⟩

/-- Charge a four-peg clearing only to the ordinary disks in the
selected group. -/
theorem clearPrice (t : Nat) {c : Board n 5} {xs : List (Move n 5)}
    (leg : LegalPath c xs) (off : Avoids Q (word c xs)) (A : Fin n → Prop)
    (pq : P ≠ Q) {D : Fin 5} (dq : D ≠ Q) (pd : P ≠ D)
    (init : ∀ i, A i → c i = P) (endAt : ∀ i, A i → run c xs i ≠ P ∧ run c xs i ≠ D) :
    2^(t+1)*(count A+1) ≤ work A xs + 2^(t+1)*(tri (t+1)+1) := by
  let f := (ranks A).get
  have mem i : A (f i) := (members _ _).mpr ⟨i,rfl⟩
  obtain ⟨ys,h⟩ := focusRanks A leg
  have initY i : c (f i) = P := init _ (mem i)
  obtain ⟨zs,lz,last,letters,_⟩ := shrink _ _ h.legal (off.sub h.letters)
    (fun i => by change c (f i) ≠ Q; rwa [initY])
  have len := congrArg List.length letters
  rw [List.length_map,length_word,length_word,h.len] at len
  rw [h.last] at last
  have start : omitPeg Q ∘ c ∘ f = fun _ => omitPeg Q P := by
    funext i; simp [initY]
  change LegalPath (omitPeg Q ∘ c ∘ f) zs at lz
  change run (omitPeg Q ∘ c ∘ f) zs = omitPeg Q ∘ run c xs ∘ f at last
  rw [start] at lz last
  have path : EvacuationLength (count A) (omitPeg Q P) (omitPeg Q D) (work A xs) := by
    refine ⟨zs,lz,?_,len⟩
    unfold count
    rw [last]
    intro i
    have e := endAt _ (mem i)
    have safe := off_after off (f i) (by rwa [initY])
    exact ⟨fun h => e.1 (omit_inj safe pq h),fun h => e.2 (omit_inj safe dq h)⟩
  have paid := tower_bound_at_evacuation (fun e => pd (omit_inj pq dq e)) path (four_tower _)
  have line := four_support (t+2) (count A+1)
  rw [costFour_succ,tri_succ (t+1),Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2,
    Nat.mul_comm (t+1) (2*2^(t+1))] at line
  simp only [Nat.mul_assoc,Nat.mul_add,Nat.mul_one] at line ⊢
  omega

theorem ordinary_step (B : Fin n → Prop) (d : Fin n) :
    count (Ordinary B (d.val+1)) ≤ count (Ordinary B d.val) + 1 := by
  by_cases b : B d
  · have eq : count (Ordinary B (d.val+1)) = count (Ordinary B d.val) := by
      apply count_congr
      intro i
      unfold Ordinary
      by_cases e : i = d
      · simp [e,b]
      · have same : i.val < d.val+1 ↔ i.val < d.val := by omega
        rw [same]
    omega
  · have eq := count_remove (A := Ordinary B (d.val+1)) (i := d) ⟨by omega,b⟩
    have same : count (fun i => Ordinary B (d.val+1) i ∧ i ≠ d) = count (Ordinary B d.val) := by
      apply count_congr
      intro i
      unfold Ordinary
      by_cases e : i = d
      · simp [e]
      · rw [show i.val < d.val+1 ↔ i.val < d.val by omega]; simp [e]
    omega

end Hanoi.Replay

end ModHanoiReplayLine
