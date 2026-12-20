import Conjectures.ArxivProblems.FrameStewart.Grosu
import Conjectures.ArxivProblems.FrameStewart.Propagation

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

section ModHanoiReplaySelect

/-! Selecting active disks and omitting unused pegs while preserving
ordered edge words. -/
namespace Hanoi.Replay
open Essential

variable {n p q k j μ L D : Nat} {w t : Word p}

def Score (μ : Nat) (w : Word p) (L D : Nat) : Prop :=
  ∃ j, ∃ V : Word p, Plays j V ∧ V.Sublist w ∧ L + V.length ≤ w.length + μ*j + D

theorem Score.weaken {L' D' : Nat} (s : Score μ w L D) (cost : L'+D ≤ L+D') :
    Score μ w L' D' := by
  obtain ⟨i,V,play,sub,h⟩ := s
  exact ⟨i,V,play,sub,by omega⟩

theorem Score.sub {L' D' : Nat} (s : Score μ w L D) (inc : w.Sublist t)
    (cost : L'+w.length+D ≤ L+t.length+D') : Score μ t L' D' := by
  obtain ⟨i,V,play,h,e⟩ := s
  exact ⟨i,V,play,h.trans inc,by omega⟩

theorem Score.mono (s : Score μ w L D) (inc : w.Sublist t) : Score μ t L D :=
  s.sub inc (by have := inc.length_le; omega)

theorem empty_play (p : Nat) : Plays 0 ([] : Word p) :=
  ⟨Fin.elim0,[],trivial,fun i => Fin.elim0 i,rfl⟩

theorem Score.empty (le : L ≤ w.length + D) : Score μ w L D :=
  ⟨0,[],empty_play p,List.nil_sublist _,by simpa⟩

theorem Plays.keep (play : Plays n w) (le : L ≤ μ*n + D) : Score μ w L D :=
  ⟨n,w,play,.refl _,by omega⟩

def liftPeg (P : Fin (k+2)) (a : Fin (k+1)) : Fin (k+2) :=
  if a.val < P.val then ⟨a.val, by omega⟩ else ⟨a.val+1, by omega⟩

theorem lift_omit (P a : Fin (k+2)) (h : a ≠ P) : liftPeg P (omitPeg P a) = a := by
  unfold liftPeg omitPeg
  by_cases lt : a.val < P.val
  · simp [lt]
  · have e : ¬a.val - 1 < P.val := by omega
    simp [lt,e,Fin.ext_iff]; omega

theorem lift_inj (P : Fin (k+2)) {a b : Fin (k+1)} (h : liftPeg P a = liftPeg P b) :
    a = b := by
  unfold liftPeg at h
  split at h <;> split at h <;> simp [Fin.ext_iff] at * <;> omega

def renameEdge (f : Fin p → Fin q) (e : Edge p) : Edge q := edge (f e.1) (f e.2)

@[simp] theorem rename_edge (f : Fin p → Fin q) (a b : Fin p) :
    renameEdge f (edge a b) = edge (f a) (f b) := by
  unfold renameEdge edge
  split
  · rfl
  · exact edge_symm _ _

theorem relabel (f : Fin p → Fin q) (ok : Fin p → Prop)
    (inj : ∀ a b, ok a → ok b → f a = f b → a = b)
    (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs)
    (init : ∀ i, ok (c i)) (dests : ∀ a ∈ xs, ok a.2) :
    ∃ ys, LegalPath (f ∘ c) ys ∧ run (f ∘ c) ys = f ∘ run c xs ∧
      word (f ∘ c) ys = (word c xs).map (renameEdge f) ∧
      ∀ i, Visits xs i → Visits ys i := by
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,rfl,fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    have hd := dests a List.mem_cons_self
    have eq : place (f ∘ c) a.1 (f a.2) = f ∘ place c a.1 a.2 := by
      funext i; by_cases e : i = a.1 <;> simp [place,e]
    obtain ⟨ys,ly,last,letters,v⟩ := ih _ leg.2
      (by intro i; by_cases e : i = a.1 <;> simp [place,e,hd,init])
      (fun b hb => dests _ (List.mem_cons_of_mem _ hb))
    refine ⟨(a.1,f a.2)::ys,⟨?_,by rwa [eq]⟩,?_,?_,?_⟩
    · refine ⟨fun h => leg.1.1 (inj _ _ (init _) hd h),?_⟩
      intro i hi
      have z := leg.1.2 i hi
      exact ⟨fun h => z.1 (inj _ _ (init _) (init _) h),fun h => z.2 (inj _ _ (init _) hd h)⟩
    · simp only [run,eq,last]
    · simp [word,eq,letters]
    · intro i h; rw [visits_cons] at h ⊢; exact h.imp id (v i)

theorem Plays.map (play : Plays n w) (f : Fin p → Fin q)
    (inj : ∀ ⦃a b⦄, f a = f b → a = b) : Plays n (w.map (renameEdge f)) := by
  obtain ⟨c,xs,hx,all,rfl⟩ := play
  obtain ⟨ys,ly,_,letters,v⟩ := relabel f (fun _ => True) (fun _ _ _ _ e => inj e)
    c xs hx (fun _ => trivial) (fun _ _ => trivial)
  exact ⟨_,ys,ly,fun i => v i (all i),letters⟩

theorem Score.map (s : Score μ w L D) (f : Fin p → Fin q)
    (inj : ∀ ⦃a b⦄, f a = f b → a = b) : Score μ (w.map (renameEdge f)) L D := by
  obtain ⟨i,V,h,sub,cost⟩ := s
  exact ⟨i,_,h.map f inj,sub.map _,by simpa⟩

theorem Avoids.dests {P : Fin p} {c : Board n p} {xs : List (Move n p)}
    (h : Avoids P (word c xs)) : ∀ a ∈ xs, a.2 ≠ P := by
  induction xs generalizing c with
  | nil => simp
  | cons a xs ih =>
    rw [word] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | m
    · exact h.step.1.2
    · exact ih h.step.2 b m

theorem Avoids.restore {P : Fin (k+2)} {c : Board n (k+2)}
    {xs : List (Move n (k+2))} (h : Avoids P (word c xs)) :
    ((word c xs).map (renameEdge (omitPeg P))).map (renameEdge (liftPeg P)) = word c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    rw [word] at h ⊢
    simp only [List.map_cons,rename_edge, lift_omit P _ h.step.1.1,
      lift_omit P _ h.step.1.2,ih h.step.2]

theorem shrink {P : Fin (k+2)} (c : Board n (k+2)) (xs : List (Move n (k+2)))
    (leg : LegalPath c xs) (away : Avoids P (word c xs)) (init : ∀ i, c i ≠ P) :
    ∃ ys, LegalPath (omitPeg P ∘ c) ys ∧ run (omitPeg P ∘ c) ys = omitPeg P ∘ run c xs ∧
      (word (omitPeg P ∘ c) ys).map (renameEdge (liftPeg P)) = word c xs ∧
      ∀ i, Visits xs i → Visits ys i := by
  obtain ⟨ys,ly,last,letters,v⟩ := relabel (omitPeg P) (· ≠ P) (fun _ _ => omit_inj)
    c xs leg init away.dests
  exact ⟨ys,ly,last,by rw [letters,away.restore],v⟩

theorem Plays.shrink {P : Fin (k+2)} {W : Word (k+2)} (play : Plays n W) (off : Avoids P W) :
    ∃ V : Word (k+1), Plays n V ∧ V.map (renameEdge (liftPeg P)) = W := by
  obtain ⟨c,xs,hx,all,rfl⟩ := play
  obtain ⟨ys,ly,_,letters,v⟩ := Replay.shrink c xs hx off (fun i => off.start (all i))
  exact ⟨_,⟨_,ys,ly,fun i => v i (all i),rfl⟩,letters⟩

theorem Support.freeOff {K B : Nat} (s : Support (k+1) μ K) (hp : 2 ≤ k+1)
    (q : PairPrice (k+1) μ B) {P : Fin (k+2)} {W : Word (k+2)}
    (play : Plays n W) (off : Avoids P W) :
    Score μ W (2*μ*n) (K+B+1) := by
  obtain ⟨V,hv,rfl⟩ := play.shrink off
  have price : Score μ V (2*μ*n) (K+B+1) := s.free hp q hv
  exact price.map _ (fun _ _ => lift_inj P)

@[simp] theorem high_zero (c : Board n p) (xs : List (Move n p)) : high 0 c xs = word c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp [high,word,ih]

/-- A visit is a board observation, possibly the initial or final board. -/
def AtPeg (c : Board n p) (xs : List (Move n p)) (i : Fin n) (P : Fin p) : Prop :=
  ∃ us vs, xs = us ++ vs ∧ run c us i = P

noncomputable def work (S : Fin n → Prop) (xs : List (Move n p)) : Nat := by
  classical
  exact xs.countP (fun a => decide (S a.1))

theorem atPeg_cons {c : Board n p} {xs : List (Move n p)} {i : Fin n} {a : Move n p} {A : Fin p} :
    AtPeg c (a::xs) i A ↔ c i = A ∨ AtPeg (place c a.1 a.2) xs i A := by
  constructor
  · rintro ⟨us,vs,eq,e⟩
    cases us with
    | nil => exact .inl e
    | cons b us =>
      have h := List.cons.inj eq
      refine .inr ⟨us,vs,h.2,?_⟩
      rw [h.1]; exact e
  · rintro (e | ⟨us,vs,eq,e⟩)
    · exact ⟨[],_,rfl,e⟩
    · exact ⟨a::us,vs,by simp [eq],e⟩

/-- The projection keeps exactly the letters of the selected ranks. -/
theorem select_full (f : Fin k → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    ∃ ys, LegalPath (c ∘ f) ys ∧ run (c ∘ f) ys = run c xs ∘ f ∧
      (word (c ∘ f) ys).Sublist (word c xs) ∧
      (∀ i, Visits xs (f i) → Visits ys i) ∧
      ((∀ i, Visits xs i → ∃ j, f j = i) → ys.length = xs.length) ∧
      (∀ i A, AtPeg c xs (f i) A ↔ AtPeg (c ∘ f) ys i A) ∧
      (∀ S, (∀ i, S i ↔ ∃ j, f j = i) → ys.length = work S xs) ∧
      ∀ r s, (∀ i : Fin k, s ≤ i.val → r ≤ (f i).val) →
        (high s (c ∘ f) ys).Sublist (high r c xs) := by
  classical
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,.refl _,fun _ h => by simp [Visits] at h,fun _ => rfl,
      by simp [AtPeg,run],fun _ _ => rfl,fun _ _ _ => .refl _⟩
  | cons a xs ih =>
    obtain ⟨ys,legal,last,sub,visit,len,obs,pay,hiSub⟩ := ih _ leg.2
    by_cases hit : ∃ i, f i = a.1
    · obtain ⟨i,hi⟩ := hit
      have same : ∀ j, f j = a.1 ↔ j = i := by
        intro j
        have a := ord i j
        have b := ord j i
        rw [← hi]
        exact ⟨fun _ => by omega,congrArg f⟩
      have update : place c a.1 a.2 ∘ f = place (c ∘ f) i a.2 := by
        funext j; simp [place,same]
      rw [update] at legal last sub obs hiSub
      have step : Legal (c ∘ f) (i,a.2) := by
        simp only [Legal,Function.comp_apply,hi]
        exact ⟨leg.1.1,fun j hj => leg.1.2 _ (by simpa only [hi] using ord j i hj)⟩
      refine ⟨(i,a.2)::ys,⟨step,legal⟩,last,?_,?_,?_,?_,?_,?_⟩
      · simp only [word,Function.comp_apply,hi]
        exact .cons_cons _ sub
      · intro j h
        rw [visits_cons] at h ⊢
        exact h.imp (fun e => ((same j).mp e.symm).symm) (visit j)
      · intro cover
        rw [List.length_cons,List.length_cons,len (fun j h => cover j ((visits_cons ..).mpr (.inr h)))]
      · intro j A
        rw [atPeg_cons,atPeg_cons,obs]
        rfl
      · intro S sel
        have mem := (sel _).mpr ⟨i,hi⟩
        rw [List.length_cons,pay S sel]
        simp [work,mem]
      · intro r s bound
        have tail := hiSub r s bound
        simp only [high,Function.comp_apply,hi]
        by_cases lo : i.val < s
        · rw [ite_eq_left lo]
          split
          · exact tail
          · exact .cons _ tail
        · have hr : ¬a.1.val < r := by have := bound i (by omega); omega
          rw [ite_eq_right lo,ite_eq_right hr]
          exact .cons_cons _ tail
    · have update : place c a.1 a.2 ∘ f = c ∘ f := by
        funext j; simp [place,show f j ≠ a.1 from fun h => hit ⟨j,h⟩]
      rw [update] at legal last sub obs hiSub
      refine ⟨ys,legal,last,?_,?_,fun cov => False.elim (hit (cov _ ((visits_cons ..).mpr (.inl rfl)))),?_,?_,?_⟩
      · rw [word]; exact .cons _ sub
      · intro i h
        exact visit i (((visits_cons ..).mp h).resolve_left (fun e => hit ⟨i,e.symm⟩))
      · intro i A
        rw [atPeg_cons,obs]
        exact or_iff_right_of_imp (fun e => ⟨[],ys,rfl,e⟩)
      · intro S sel
        have miss := mt (sel _).mp hit
        rw [pay S sel]
        simp [work,miss]
      · intro r s bound
        simp only [high]
        split
        · exact hiSub r s bound
        · exact .cons _ (hiSub r s bound)

theorem select (f : Fin k → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    ∃ ys, LegalPath (c ∘ f) ys ∧ run (c ∘ f) ys = run c xs ∘ f ∧
      (word (c ∘ f) ys).Sublist (word c xs) ∧
      (∀ i, Visits xs (f i) → Visits ys i) ∧
      ((∀ i, Visits xs i → ∃ j, f j = i) → ys.length = xs.length) ∧
      ∀ r s, (∀ i : Fin k, s ≤ i.val → r ≤ (f i).val) →
        (high s (c ∘ f) ys).Sublist (high r c xs) := by
  obtain ⟨ys,ly,last,sub,hit,len,_,_,hi⟩ := select_full f ord c xs leg
  exact ⟨ys,ly,last,sub,hit,len,hi⟩

theorem rank_mem (i : Fin n) : i ∈ List.finRange n :=
  List.mem_iff_get.mpr ⟨⟨i.val,by simp⟩,by simp⟩

theorem rank_order (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt; simpa [Fin.lt_def] using lt

noncomputable def ranks (A : Fin n → Prop) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun i => decide (A i))

@[simp] theorem mem_ranks {A : Fin n → Prop} {i : Fin n} : i ∈ ranks A ↔ A i := by
  classical
  simp [ranks]

theorem ranks_sorted (A : Fin n → Prop) : (ranks A).Pairwise (· < ·) :=
  List.Pairwise.filter _ (rank_order n)

theorem selectRanks (A : Fin n → Prop) (c : Board n p) (xs : List (Move n p))
    (leg : LegalPath c xs) (vis : ∀ i, A i → Visits xs i) :
    ∃ ys, LegalPath (c ∘ (ranks A).get) ys ∧
      run (c ∘ (ranks A).get) ys = run c xs ∘ (ranks A).get ∧
      (word (c ∘ (ranks A).get) ys).Sublist (word c xs) ∧
      (∀ i, Visits ys i) ∧ ((∀ i, Visits xs i → A i) → ys.length = xs.length) := by
  obtain ⟨ys,ly,last,sub,h,len,_⟩ := select _ (order_get _ (ranks_sorted A)) c xs leg
  refine ⟨ys,ly,last,sub,fun i => h i (vis _ (mem_ranks.mp (List.get_mem ..))),?_⟩
  exact fun a => len (fun i vi => List.mem_iff_get.mp (mem_ranks.mpr (a i vi)))

noncomputable def count (A : Fin n → Prop) := (ranks A).length

theorem active (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    Plays (count (Visits xs)) (word c xs) := by
  obtain ⟨ys,ly,_,sub,all,len⟩ := selectRanks (Visits xs) c xs leg (fun _ => id)
  exact ⟨_,ys,ly,all,sub.eq_of_length (by simp [len (fun _ => id)])⟩

theorem count_union {A B : Fin n → Prop} (cover : ∀ i, A i ∨ B i) :
    count A + count B = n + count (fun i => A i ∧ B i) := by
  classical
  have aux (ds : List (Fin n)) :
      (ds.filter (fun i => decide (A i))).length + (ds.filter (fun i => decide (B i))).length =
      ds.length + (ds.filter (fun i => decide (A i ∧ B i))).length := by
    induction ds with
    | nil => rfl
    | cons i ds ih =>
      have := cover i
      by_cases a : A i <;> by_cases b : B i <;>
        simp [List.filter,a,b] at ih this ⊢ <;> omega
  simpa [count,ranks] using aux (List.finRange n)

theorem count_compl (A : Fin n → Prop) :
    count A + count (fun i => ¬A i) = n := by
  have eq := count_union (A := A) (B := fun i => ¬A i) (fun i => Classical.em (A i))
  have zero : ranks (fun i => A i ∧ ¬A i) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    simp
  simpa only [count,zero,List.length_nil,Nat.add_zero] using eq

/-- The disks not visited on the left project to an essential path on
the right which still avoids the right blocked peg. -/
theorem Fork.missing (f : Fork n w) :
    ∃ m, ∃ V : Word p, m + count (Visits f.xs) = n ∧
      Plays m V ∧ V.Sublist (word f.v f.ys) ∧ Avoids f.Q V := by
  let A := fun i => ¬ Visits f.xs i
  obtain ⟨ys,ly,_,sub,vis,_,hs⟩ := select _ (order_get _ (ranks_sorted A)) _ _ f.right
  have missed (i) : ¬ Visits f.xs ((ranks A).get i) := (mem_ranks (A := A)).mp (List.get_mem _ i)
  refine ⟨count A,_,by rw [Nat.add_comm]; exact count_compl _,⟨_,ys,ly,?_,rfl⟩,sub,?_⟩
  · exact fun i => vis i ((f.seen _).resolve_left (missed i))
  · have sub' := hs f.low 0 (fun i _ => Nat.le_of_not_gt (fun lt => missed i (f.loL _ lt)))
    rw [high_zero] at sub'
    exact f.offR.sub sub'

end Hanoi.Replay

end ModHanoiReplaySelect

section ModHanoiReplayThree

/-! Three pegs. The price with the first letter unavailable follows by
choosing the right side of the cut. -/
namespace Hanoi.Replay
open Essential

variable {p n μ D : Nat} {w : Word p}

theorem pair_of_scores {X Y : Word p} {a b d e : Nat}
    (left : Score μ X a d) (right : Score μ Y b e)
    (enough : 2*μ*n + d + e ≤ a+b+D) :
    ∃ i j, ∃ U V : Word p, Plays i U ∧ U.Sublist X ∧
      Plays j V ∧ V.Sublist Y ∧
      2*μ*n + U.length + V.length ≤ X.length + Y.length + μ*(i+j) + D := by
  obtain ⟨i,U,pu,su,hu⟩ := left
  obtain ⟨j,V,pv,sv,hv⟩ := right
  exact ⟨i,j,U,V,pu,su,pv,sv,by rw [Nat.mul_add]; omega⟩

theorem Plays.size (h : Plays n w) : n ≤ w.length := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  rw [length_word]
  exact Grosu.disk_count n p c xs hx all

theorem two_size {W : Word 2} (h : Plays n W) : n ≤ 1 := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  by_cases hn : n ≤ 1
  · exact hn
  let d : Fin n := ⟨1,by omega⟩
  have no (b : Board n 2) (ys : List (Move n 2)) (leg : LegalPath b ys) : ¬Visits ys d := by
    induction ys generalizing b with
    | nil => simp [Visits]
    | cons a ys ih =>
      rw [visits_cons]
      intro v
      have eq := v.resolve_right (ih _ leg.2)
      let s : Fin n := ⟨0,by omega⟩
      have clear := leg.1.2 s (by rw [eq]; exact show s < d from Nat.zero_lt_succ _)
      have diff := leg.1.1
      omega
  exact False.elim (no c xs hx (all d))

theorem three_off_size {P : Fin 3} {W : Word 3} (h : Plays n W)
    (away : Avoids P W) : n ≤ 1 := by
  obtain ⟨_,v,_⟩ := h.shrink away
  exact two_size v

theorem pairThree (μ : Nat) : PairPrice 3 μ (2*μ) := by
  intro m c xs ys P Q _ lx ly ax ay seen
  have a := active c xs lx
  have b := active c ys ly
  have low := count_union seen
  have x := three_off_size a ax
  have y := three_off_size b ay
  have eq := Nat.mul_le_mul_left μ (show m ≤ count (Visits xs)+count (Visits ys) by omega)
  have small := Nat.mul_le_mul_left μ (show m ≤ 2 by omega)
  rw [Nat.mul_add] at eq
  rw [Nat.mul_comm μ 2] at small
  have result := pair_of_scores (n := m) (D := 2*μ)
    (a.keep (μ := μ) (D := 0) (Nat.le_refl _)) (b.keep (μ := μ) (D := 0) (Nat.le_refl _))
    (by rw [Nat.mul_assoc]; omega)
  simpa only [length_word] using result

def threeDeficit : Nat → Nat
  | 0 => 3
  | t+1 => 2*threeDeficit t + 2*2^(t+1) + 1

theorem threeLine (t : Nat) : Support 3 (2^(t+1)) (threeDeficit t) := by
  induction t with
  | zero =>
    intro n c xs leg all
    have h := Grosu.twice_minus_pairs n 2 c xs leg all
    change 2*n - 3 ≤ xs.length at h
    change 2*n ≤ xs.length + 3
    omega
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm,threeDeficit]
    exact ih.double (by decide) (pairThree _)

theorem three_exact (t : Nat) : threeDeficit t + 1 = 2^(t+1)*(t+2) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [threeDeficit,Nat.pow_succ 2 (t+1), Nat.mul_comm (2^(t+1)) 2, Nat.mul_assoc,
      show t.succ+2=t+2+1 from rfl,Nat.mul_add,Nat.mul_one]
    omega

theorem three_price_constant (t : Nat) :
    threeDeficit t + 2*2^(t+1) + 1 = 2^(t+1)*(t+4) := by
  have h := three_exact t
  rw [show t+4=t+2+2 from rfl,Nat.mul_add,Nat.mul_comm _ 2]
  omega

theorem freeThree (t : Nat) {W : Word 3} (h : Plays n W) :
    Score (2^(t+1)) W (2*2^(t+1)*n) (2^(t+1)*(t+4)) := by
  rw [← three_price_constant]
  exact Support.free (threeLine t) (by decide) (pairThree _) h

theorem freeThreeOff (t : Nat) {P : Fin 4} {W : Word 4} (h : Plays n W)
    (away : Avoids P W) : Score (2^(t+1)) W (2*2^(t+1)*n) (2^(t+1)*(t+4)) := by
  rw [← three_price_constant]
  exact Support.freeOff (threeLine t) (by decide) (pairThree _) h away

theorem suffix_trim {α : Type} {as bs cs : List α} (sub : as <:+ bs ++ cs)
    (bound : as.length ≤ cs.length) : as <:+ cs := by
  induction bs with
  | nil => simpa using sub
  | cons b bs ih =>
    obtain ⟨ds,h⟩ := sub
    cases ds with
    | nil =>
      have e := congrArg List.length h
      simp at e; omega
    | cons d ds =>
      exact ih ⟨ds,(List.cons.inj h).2⟩

/-- The first letter is counted but is unavailable in the replay.
If the right arm takes the entire word the left arm has length at
most one, and all but one disk must be active on the left. -/
theorem firstThree (t : Nat) {a : Edge 3} {W : Word 3} (h : Plays n (a::W)) :
    Score (2^(t+1)) W (2*2^(t+1)*n) (2^(t+1)*(t+4)+1) := by
  obtain ⟨c,xs,lx,all,eq⟩ := h
  obtain ⟨f⟩ := fork (by decide) c xs lx all
  rw [eq] at f
  by_cases short : f.ys.length ≤ W.length
  · have inc : word f.v f.ys <:+ W :=
      suffix_trim (bs := [a]) f.suf (by rwa [length_word])
    obtain ⟨j,V,hv,sub,pay⟩ := f.rightPrice (threeLine t) (pairThree _)
    rw [List.length_cons,three_price_constant] at pay
    exact ⟨j,V,hv,sub.trans inc.sublist,by omega⟩
  · obtain ⟨m,V,add,play,_,off⟩ := f.missing
    have hi := three_off_size play off
    have lo := (active _ _ f.left).size
    rw [length_word] at lo
    have len := f.len
    rw [List.length_cons] at len
    have enough := Nat.mul_le_mul_left (2^(t+1)) (show 2*n ≤ t+4 by omega)
    rw [← Nat.mul_assoc,Nat.mul_comm _ 2] at enough
    exact Score.empty (by omega)

theorem firstThreeOff (t : Nat) {P : Fin 4} {a : Edge 4} {W : Word 4}
    (h : Plays n (a::W)) (away : Avoids P (a::W)) :
    Score (2^(t+1)) W (2*2^(t+1)*n) (2^(t+1)*(t+4)+1) := by
  obtain ⟨V,play,eq⟩ := h.shrink away
  cases V with
  | nil => simp at eq
  | cons b bs =>
    have tail := (List.cons.inj eq).2
    rw [← tail]
    exact (firstThree t play).map _ (fun _ _ => lift_inj P)

end Hanoi.Replay

end ModHanoiReplayThree

section ModHanoiReplayTower

/-! Tower prices. If a single large disk moves from a separate peg
onto the original tower peg, reverse just that edge in the replay. -/
namespace Hanoi.Replay
open Essential FrameLevels

variable {n p k : Nat} {W : Word p}

def Tower (n : Nat) (A : Fin p) (w : Word p) : Prop :=
  ∃ xs : List (Move n p), LegalPath (fun _ => A) xs ∧ (∀ i, Visits xs i) ∧
    (word (fun _ => A) xs).Sublist w

theorem Tower.inc {A : Fin p} {U : Word p} (h : Tower n A U) (sub : U.Sublist W) :
    Tower n A W := by
  obtain ⟨xs,hx,all,w⟩ := h
  exact ⟨xs,hx,all,w.trans sub⟩

theorem Tower.shrink {w : Word (k+2)} {P A : Fin (k+2)} (h : Tower n A w)
    (off : Avoids P w) :
    ∃ V, Tower n (omitPeg P A) V ∧ (V.map (renameEdge (liftPeg P))).Sublist w := by
  obtain ⟨xs,hx,all,sub⟩ := h
  have a := off.sub sub
  obtain ⟨ys,hy,_,eq,vis⟩ := Replay.shrink _ xs hx a (fun i => a.start (all i))
  exact ⟨_,⟨ys,hy,fun i => vis i (all i),.refl _⟩,by simpa only [Function.comp_def,← eq] using sub⟩

/-- A disk larger than all the others is irrelevant until its first move. -/
theorem changeBase (c d : Board n p) (j : Fin n) (last : ∀ i, i ≠ j → i < j)
    (same : ∀ i, i ≠ j → c i = d i) (xs : List (Move n p)) (leg : LegalPath c xs)
    (fixed : ¬Visits xs j) :
    LegalPath d xs ∧ word d xs = word c xs ∧ ∀ i, i ≠ j → run c xs i = run d xs i := by
  induction xs generalizing c d with
  | nil => exact ⟨trivial,rfl,same⟩
  | cons a xs ih =>
    have ne : a.1 ≠ j := fun eq => fixed ⟨_,List.mem_cons_self,eq⟩
    have step : Legal d a := by
      have h := same a.1 ne
      refine ⟨by rw [← h]; exact leg.1.1,?_⟩
      intro i hi
      have lt := last _ ne
      rw [← h,← same i (by omega)]
      exact leg.1.2 i hi
    have next : ∀ i, i ≠ j → place c a.1 a.2 i = place d a.1 a.2 i :=
      fun i h => by simp [place,same i h]
    obtain ⟨ly,eq,after⟩ := ih _ _ next leg.2 (fun v => fixed ((visits_cons ..).mpr (.inr v)))
    exact ⟨⟨step,ly⟩,by simp [word,eq,same a.1 ne],after⟩

theorem towerArrival (c : Board n p) (j : Fin n) (A : Fin p)
    (others : ∀ i, i ≠ j → i < j ∧ c i = A)
    (xs : List (Move n p)) (leg : LegalPath c (xs ++ [(j,A)]))
    (idle : ∀ m ∈ xs, m.1 ≠ j) : Tower n A (word c (xs ++ [(j,A)])) := by
  let d : Board n p := fun _ => A
  obtain ⟨before,after⟩ := (legalPath_append ..).mp leg
  have old := run_stationary c j xs idle
  have new := run_stationary d j xs idle
  change run d xs j = A at new
  obtain ⟨ld,eq,last⟩ := changeBase c d j (fun i ne => (others i ne).1)
    (fun i ne => (others i ne).2) xs before (fun ⟨m,hm,e⟩ => idle m hm e)
  have step : Legal (run d xs) (j,c j) := by
    simp only [Legal,new,← old]
    exact ⟨after.1.1.symm,fun i lt => by
      rw [← last i (by omega)]; exact (after.1.2 i lt).symm⟩
  refine ⟨xs ++ [(j,c j)],(legalPath_append ..).mpr ⟨ld,step,trivial⟩,?_,?_⟩
  · intro i
    rw [visits_append]
    by_cases e : i = j
    · subst i; exact .inr ⟨_,List.mem_cons_self,rfl⟩
    · left
      apply Classical.byContradiction
      intro nv
      have fix := run_stationary c i xs (fun m hm e => nv ⟨m,hm,e⟩)
      exact (after.1.2 i (others i e).1).2 (fix.trans (others i e).2)
  · change (word d _).Sublist _
    simp only [word_append,word,new,old,eq,edge_symm A (c j)]
    exact .refl _

/-- It suffices that all but the largest are on A, and its first move
is incident with A. -/
theorem toTower (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs)
    (all : ∀ i, Visits xs i) (A : Fin p)
    (special : ∀ j, c j ≠ A → (∀ i, i ≠ j → i < j ∧ c i = A) ∧
      ∀ us B vs, xs = us ++ (j,B)::vs → (∀ m ∈ us, m.1 ≠ j) → B = A) :
    Tower n A (word c xs) := by
  by_cases tower : ∀ i, c i = A
  · have eq : c = fun _ => A := funext tower
    subst c; exact ⟨xs,leg,all,.refl _⟩
  obtain ⟨j,ne⟩ := Classical.not_forall.mp tower
  obtain ⟨us,B,vs,eq,idle⟩ := first_disk_move j xs (all j)
  have e := (special j ne).2 us B vs eq idle
  subst B
  have join : xs = (us ++ [(j,A)]) ++ vs := by simp [eq]
  rw [join] at leg ⊢
  rw [word_append]
  exact (towerArrival c j A (special j ne).1 us ((legalPath_append ..).mp leg).1 idle).inc
    (List.sublist_append_left ..)

/-- Before the last move in a clearing, if two disks end on the same
peg, the smaller one must move again from the larger one's first move. -/
theorem active_after (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs)
    {i j : Fin n} (lt : i < j) (vj : Visits xs j) (together : run c xs i = run c xs j) :
    Visits xs i := by
  apply Classical.byContradiction
  intro nv
  have fix : ∀ m ∈ xs, m.1 ≠ i := fun m hm e => nv ⟨m,hm,e⟩
  have apart : c j ≠ c i := fun e => (barrier i j lt c xs leg nv).1 e vj
  exact blocked_larger_stays_off c lt xs leg fix apart
    (together.symm.trans (run_stationary c i xs fix))

theorem towerThreeSave (A : Fin 3) (xs : List (Move (k+2) 3))
    (leg : LegalPath (fun _ => A) xs) (all : ∀ i, Visits xs i) :
    ∃ V, Plays (k+2) V ∧ V.Sublist (word (fun _ => A) xs) ∧
      V.length + 2^k ≤ xs.length + 1 := by
  let c : Board (k+2) 3 := fun _ => A
  let b := Fin.last (k+1)
  let d : Fin (k+2) := ⟨k,by omega⟩
  have lt : d < b := by simp [d,b,Fin.lt_def]
  obtain ⟨us,B,vs,eq,idle⟩ := first_disk_move b xs (all b)
  subst xs
  have ⟨lu,lv⟩ := (legalPath_append ..).mp leg
  have vb : Visits us d := by
    apply Classical.byContradiction
    intro nv
    have ed := run_stationary c d us (fun m hm e => nv ⟨m,hm,e⟩)
    exact (lv.1.2 d lt).1 (ed.trans (run_stationary c b us idle).symm)
  obtain ⟨as,D,bs,eu,idled⟩ := first_disk_move d us vb
  subst us
  let rest := (d,D)::bs
  have pre : LegalPath c as := ((legalPath_append ..).mp lu).1
  have lr : LegalPath (run c as) rest := ((legalPath_append ..).mp lu).2
  have whole : LegalPath (run c as) (rest ++ (b,B)::vs) :=
    (legalPath_append ..).mpr ⟨lr,by rw [← run_append]; exact lv⟩
  have cover (i : Fin (k+2)) : Visits (rest ++ (b,B)::vs) i := by
    rw [visits_append]
    have vd : Visits rest d := ⟨_,List.mem_cons_self,rfl⟩
    by_cases ib : i = b
    · exact .inr ⟨_,List.mem_cons_self,ib.symm⟩
    by_cases id : i = d
    · exact .inl (id.symm ▸ vd)
    have bval : b.val = k+1 := rfl
    have dval : d.val = k := rfl
    apply Or.inl
    apply active_after _ _ lr (show i < d by omega) vd
    rw [← run_append]
    have hd := lv.1.2 d lt
    have hi := lv.1.2 i (show i < b by omega)
    have ne := lv.1.1
    change run c (as ++ (d,D)::bs) i = run c (as ++ (d,D)::bs) d
    dsimp only [c] at *
    omega
  have saved : 2^k ≤ as.length+1 := by
    let f : Fin (k+1) → Fin (k+2) := fun i => i.castAdd 1
    have cut : LegalPath c ([] ++ (as ++ [(d,D)])) :=
      ((legalPath_append c (as ++ [(d,D)]) bs).mp (by simpa using lu)).1
    have vis : Visits ([] ++ (as ++ [(d,D)])) (f (Fin.last k)) :=
      ⟨(d,D),by simp,rfl⟩
    have cost := tower_at_visit f (fun _ _ lt => lt) c [] _ cut vis A
      (Reach.refl _) (three_tower (k+1))
    have := Nat.two_pow_pos k
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.pow_succ] at cost
    omega
  refine ⟨_,⟨_,_,whole,cover,rfl⟩,?_,?_⟩
  · rw [List.append_assoc,word_append _ as]
    exact List.sublist_append_right ..
  · simp only [length_word,rest,List.length_append,List.length_cons]
    omega

theorem towerThree (t : Nat) {A : Fin 3} {w : Word 3} (h : Tower n A w) :
    Score (2^(t+1)) w (2*2^(t+1)*n) (2^(t+1)*(t+2)+1) := by
  obtain ⟨xs,leg,all,inc⟩ := h
  apply Score.mono _ inc
  match n with
  | 0 => exact Score.empty (by simp)
  | 1 =>
    have x := Nat.mul_le_mul_left (2^(t+1)) (show 2 ≤ t+2 by omega)
    rw [Nat.mul_comm _ 2] at x
    exact Score.empty (by rw [Nat.mul_one]; omega)
  | k+2 =>
    obtain ⟨V,play,sub,len⟩ := towerThreeSave A xs leg all
    refine ⟨_,V,play,sub,?_⟩
    have line := three_support (t+1) k
    have ha := Nat.two_pow_pos (t+1)
    have hb := Nat.two_pow_pos k
    rw [length_word,Nat.mul_assoc]
    simp only [Nat.mul_add,Nat.mul_one] at line ⊢
    omega

theorem towerThreeOff (t : Nat) {P A : Fin 4} {w : Word 4} (h : Tower n A w)
    (off : Avoids P w) : Score (2^(t+1)) w (2*2^(t+1)*n) (2^(t+1)*(t+2)+1) := by
  obtain ⟨V,hv,sub⟩ := h.shrink off
  exact ((towerThree t hv).map _ (fun _ _ => lift_inj P)).mono sub

end Hanoi.Replay

end ModHanoiReplayTower

section ModHanoiReplayFour

/-! Prices for two arms each using three of four pegs. -/
namespace Hanoi.Replay
open Essential FrameLevels IntervalBound

variable {n p r : Nat} {A B : Fin p}

def OneEdge (A B : Fin p) (w : Word p) := ∀ e ∈ w, e = edge A B

theorem OneEdge.sub {U V : Word p} (h : OneEdge A B V) (inc : U.Sublist V) :
    OneEdge A B U := fun e he => h e (inc.subset he)

theorem edge_cases {a b : Fin p} (eq : edge a b = edge A B) :
    a = A ∧ b = B ∨ a = B ∧ b = A := by
  unfold edge at eq
  split at eq <;> split at eq <;> simp only [Prod.mk.injEq] at eq <;> omega

theorem OneEdge.tail {c : Board n p} {xs : List (Move n p)} {a : Move n p}
    (h : OneEdge A B (high r c (a::xs))) :
    OneEdge A B (high r (place c a.1 a.2) xs) := by
  simp only [high] at h
  split at h
  · exact h
  · exact fun e he => h e (List.mem_cons_of_mem _ he)

theorem OneEdge.head {c : Board n p} {xs : List (Move n p)} {a : Move n p}
    (h : OneEdge A B (high r c (a::xs))) (ge : r ≤ a.1.val) : edge (c a.1) a.2 = edge A B := by
  simp only [high,ite_eq_right (Nat.not_lt_of_le ge)] at h
  exact h _ List.mem_cons_self

theorem OneEdge.starts {c : Board n p} {xs : List (Move n p)}
    (h : OneEdge A B (high r c xs)) {i : Fin n} (ge : r ≤ i.val) (v : Visits xs i) :
    c i = A ∨ c i = B := by
  induction xs generalizing c with
  | nil => simp [Visits] at v
  | cons a xs ih =>
    by_cases hi : a.1 = i
    · subst i; have := edge_cases (h.head ge); omega
    · have z := ih h.tail (((visits_cons ..).mp v).resolve_left hi)
      simpa [place,Ne.symm hi] using z

theorem OneEdge.blocks {c : Board n p} {xs : List (Move n p)}
    (h : OneEdge A B (high r c xs)) (leg : LegalPath c xs) {i j : Fin n}
    (ge : r ≤ i.val) (lt : i < j) (hi : c i = A ∨ c i = B) : ¬Visits xs j := by
  induction xs generalizing c with
  | nil => simp [Visits]
  | cons a xs ih =>
    intro v
    rcases (visits_cons ..).mp v with eq | seen
    · subst j
      have e := edge_cases (h.head (by omega))
      have clear := leg.1.2 i lt
      rcases e with ⟨ea,eb⟩ | ⟨ea,eb⟩
      · exact hi.elim (fun u => clear.1 (u.trans ea.symm)) (fun u => clear.2 (u.trans eb.symm))
      · exact hi.elim (fun u => clear.2 (u.trans eb.symm)) (fun u => clear.1 (u.trans ea.symm))
    · apply ih h.tail leg.2 _ seen
      by_cases eq : i = a.1
      · subst i; simp [place]; have := edge_cases (h.head ge); omega
      · simpa [place,eq] using hi

theorem OneEdge.first (c : Board n p) (us : List (Move n p)) {i : Fin n} {D : Fin p}
    {vs : List (Move n p)} (h : OneEdge A B (high i.val c (us ++ (i,D)::vs)))
    (idle : ∀ a ∈ us, a.1 ≠ i) (ne : c i ≠ A) : D = A := by
  induction us generalizing c with
  | nil =>
    have eq := edge_cases (OneEdge.head (a := (i,D)) (xs := vs) h (Nat.le_refl _))
    simp only at eq; omega
  | cons a us ih =>
    rw [List.cons_append] at h
    exact ih _ h.tail (fun b hb => idle b (List.mem_cons_of_mem _ hb))
      (by simpa [place,Ne.symm (idle _ List.mem_cons_self)] using ne)

/-- For a group active on a path, suppose every member starting off A
and all larger disks use only one edge incident with A. Then the whole
group admits a replay starting on A. -/
theorem towerGroup (S : Fin n → Prop) (c : Board n p) (xs : List (Move n p))
    (leg : LegalPath c xs) (vis : ∀ i, S i → Visits xs i) (A : Fin p)
    (single : ∀ i : Fin n, S i → c i ≠ A → ∃ B, OneEdge A B (high i.val c xs)) :
    Tower (count S) A (word c xs) := by
  let f := (ranks S).get
  have order : ∀ i j, i < j → f i < f j := order_get _ (ranks_sorted S)
  obtain ⟨ys,ly,_,sub,hit,_,inc⟩ := select f order c xs leg
  have inS (i) : S (f i) := (mem_ranks (A := S)).mp (List.get_mem _ i)
  have all i := hit i (vis _ (inS i))
  have one (i) (ne : (c ∘ f) i ≠ A) :
      ∃ B, OneEdge A B (high i.val (c ∘ f) ys) := by
    obtain ⟨B,h⟩ := single _ (inS i) ne
    refine ⟨B,h.sub (inc _ _ ?_)⟩
    intro j hj
    by_cases eq : i = j
    · subst j; exact Nat.le_refl _
    · exact Nat.le_of_lt (order i j (by omega))
  apply Tower.inc _ sub
  apply toTower _ _ ly all
  intro j ne
  obtain ⟨B,h⟩ := one j ne
  have cj := h.starts (Nat.le_refl _) (all j)
  refine ⟨?_,fun us D vs eq idle => OneEdge.first _ us (eq ▸ h) idle ne⟩
  intro i diff
  have lt : i < j := by
    apply Classical.byContradiction
    intro bad
    exact h.blocks ly (Nat.le_refl _) (by omega) cj (all i)
  refine ⟨lt,?_⟩
  apply Classical.byContradiction
  intro ni
  obtain ⟨_,h'⟩ := one i ni
  exact h'.blocks ly (Nat.le_refl _) lt (h'.starts (Nat.le_refl _) (all i)) (all j)

theorem proper (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    ∀ e ∈ word c xs, e.1 < e.2 := by
  induction xs generalizing c with
  | nil => simp [word]
  | cons a xs ih =>
    rw [word]
    intro e he
    rcases List.mem_cons.mp he with rfl | v
    · have ne : c a.1 ≠ a.2 := leg.1.1
      unfold edge; split <;> simp only <;> omega
    · exact ih _ leg.2 _ v

theorem OneEdge.of_four {P Q I : Fin 4} {W : Word 4} (diff : P ≠ Q)
    (ip : I ≠ P) (iq : I ≠ Q) (off : Avoids Q W) (locked : Avoids I W)
    (valid : ∀ e ∈ W, e.1 < e.2) : ∃ T, OneEdge P T W := by
  by_cases empty : W = []
  · exact ⟨P,by simp [empty,OneEdge]⟩
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil W empty
  have u := off _ ha
  have v := locked _ ha
  have lt := valid _ ha
  have ex : ∃ T, T ≠ P ∧ T ≠ I ∧ T ≠ Q := by
    by_cases h : a.1 = P
    · exact ⟨a.2,by omega,v.2,u.2⟩
    · exact ⟨a.1,h,v.1,u.1⟩
  obtain ⟨T,tp,ti,tq⟩ := ex
  have cover (b : Fin 4) (bq : b ≠ Q) (bi : b ≠ I) : b = P ∨ b = T := by omega
  refine ⟨T,?_⟩
  rintro ⟨b,d⟩ h
  have hb := cover b (off _ h).1 (locked _ h).1
  have hd := cover d (off _ h).2 (locked _ h).2
  have bd : b < d := valid _ h
  unfold edge; split <;> congr 1 <;> omega

/-- One side has an earlier exterior blocker for every exterior member
on the other. An empty set is allowed. -/
theorem earlier (U V : Fin n → Prop) :
    (∀ i, U i → ∃ j, V j ∧ j ≤ i) ∨ (∀ j, V j → ∃ i, U i ∧ i ≤ j) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  obtain ⟨i,h⟩ := Classical.not_forall.mp no
  have hi : U i := Classical.byContradiction (fun neg => h (fun a => False.elim (neg a)))
  intro j hj
  exact ⟨i,hi,Nat.le_of_not_gt (fun gt => h (fun _ => ⟨j,hj,Nat.le_of_lt gt⟩))⟩

theorem fourTowerArm (c : Board n 4) (xs ys : List (Move n 4))
    (P Q : Fin 4) (diff : P ≠ Q) (ly : LegalPath c ys)
    (ax : Avoids P (word c xs)) (ay : Avoids Q (word c ys))
    (sep : ∀ i, Visits xs i → ¬Visits ys i)
    (earlierX : ∀ i, Visits ys i ∧ c i ≠ P → ∃ j, (Visits xs j ∧ c j ≠ Q) ∧ j ≤ i) :
    Tower (count (Visits ys)) P (word c ys) := by
  apply towerGroup _ _ _ ly (fun _ => id)
  intro i vi ne
  obtain ⟨j,⟨vj,off⟩,le⟩ := earlierX i ⟨vi,ne⟩
  have h := high_sub i.val c ys
  exact OneEdge.of_four diff (ax.start vj) off (ay.sub h) (locked j le c ys ly (sep j vj))
    (fun e he => proper c ys ly e (h.subset he))

theorem pairFour (t : Nat) :
    PairPrice 4 (2^(t+1)) (2*2^(t+1)*(t+3)+1) := by
  intro m c xs ys P Q diff lx ly ax ay seen
  let μ := 2^(t+1)
  let D := 2*μ*(t+3)+1
  have a := freeThreeOff t (active c xs lx) ax
  have b := freeThreeOff t (active c ys ly) ay
  have eq := count_union seen
  have normal : μ*(t+2) + μ*(t+4) = 2*μ*(t+3) := by
    simp only [Nat.mul_add,Nat.mul_assoc]; omega
  by_cases sep : ∀ i, Visits xs i → ¬Visits ys i
  · have tot := Nat.mul_le_mul_left (2*μ)
      (show m ≤ count (Visits xs) + count (Visits ys) by omega)
    rw [Nat.mul_add] at tot
    rcases earlier (fun i => Visits ys i ∧ c i ≠ P) (fun i => Visits xs i ∧ c i ≠ Q)
      with l | r
    · have cost := towerThreeOff t (fourTowerArm c xs ys P Q diff ly ax ay sep l) ay
      have paid := pair_of_scores (n := m) (D := D) a cost (by
        dsimp only [D,μ] at *; omega)
      simpa only [length_word] using paid
    · have cost := towerThreeOff t (fourTowerArm c ys xs Q P diff.symm lx ay ax
        (fun i hy hx => sep i hx hy) r) ax
      have paid := pair_of_scores (n := m) (D := D) cost b (by
        dsimp only [D,μ] at *; omega)
      simpa only [length_word] using paid
  · obtain ⟨i,h⟩ := Classical.not_forall.mp sep
    have both : Visits xs i ∧ Visits ys i :=
      Classical.byContradiction (fun no => h (fun x y => no ⟨x,y⟩))
    have pos : 0 < count (fun i => Visits xs i ∧ Visits ys i) :=
      List.length_pos_of_mem (mem_ranks.mpr both)
    have tot := Nat.mul_le_mul_left (2*μ)
      (show m+1 ≤ count (Visits xs) + count (Visits ys) by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at tot
    have step : μ*(t+4) = μ*(t+3)+μ := by rw [show t+4=t+3+1 from rfl,Nat.mul_add,Nat.mul_one]
    have paid := pair_of_scores (n := m) (D := D) a b (by
      dsimp only [D,μ] at *
      rw [Nat.mul_assoc 2 _ (t+3)]
      omega)
    simpa only [length_word] using paid

def fourDeficit : Nat → Nat
  | 0 => 6
  | t+1 => 2*fourDeficit t + (2*2^(t+1)*(t+3)+1) + 1

theorem fourLine (t : Nat) : Support 4 (2^(t+1)) (fourDeficit t) := by
  induction t with
  | zero =>
    intro n c xs leg all
    have h := Grosu.twice_minus_pairs n 3 c xs leg all
    change 2*n - 6 ≤ xs.length at h
    change 2*n ≤ xs.length + 6
    omega
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm,fourDeficit]
    exact ih.double (by decide) (pairFour t)

theorem four_price_constant (t : Nat) :
    fourDeficit t + (2*2^(t+1)*(t+3)+1) + 1 = 2^(t+1)*tri (t+4) := by
  induction t with
  | zero => decide
  | succ t ih =>
    change fourDeficit (t+1) + (2*2^(t+1+1)*(t+4)+1) + 1 = 2^(t+1+1)*tri (t+4+1)
    rw [fourDeficit,Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2,tri_succ (t+4)]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at ih ⊢
    omega

theorem freeFour (t : Nat) {w : Word 4} (h : Plays n w) :
    Score (2^(t+1)) w (2*2^(t+1)*n) (2^(t+1)*tri (t+4)) := by
  rw [← four_price_constant]
  exact Support.free (fourLine t) (by decide) (pairFour t) h

theorem freeFourOff (t : Nat) {P : Fin 5} {w : Word 5} (h : Plays n w)
    (off : Avoids P w) : Score (2^(t+1)) w (2*2^(t+1)*n) (2^(t+1)*tri (t+4)) := by
  rw [← four_price_constant]
  exact Support.freeOff (fourLine t) (by decide) (pairFour t) h off

end Hanoi.Replay

end ModHanoiReplayFour

section ModHanoiReplayFourExact

/-! The four-peg tower theorem from unconstrained essential replays.
No hypothesis about distances between non-tower boards is needed. -/
namespace Hanoi.Replay
open Essential FrameLevels IntervalBound Propagation

theorem four_deficit_exact (t : Nat) :
    4*fourDeficit t + costFour (t+3) + 7 = 2^(t+3)*tri (t+3) := by
  have line := four_price_constant t
  rw [tri_succ (t+3)] at line
  rw [costFour_succ, Nat.mul_comm (t+2) (2^(t+3))]
  have mul (n : Nat) : 2^(t+3)*n = 4*(2^(t+1)*n) := by
    rw [show t+3=t+1+2 by omega,Nat.pow_add,show 2^2=4 by decide]
    ac_rfl
  rw [mul,mul]
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at line ⊢
  omega

theorem four_lower (l e : Nat) :
    EssentialLowerBound (start 1 (l+2)+e) 4 ((cost 1 (l+2) e+10)/4) := by
  rw [startFour,cost,baseFour]
  cases l with
  | zero =>
    change EssentialLowerBound (3+e) 4 ((5+4*e+10)/4)
    rw [show (5+4*e+10)/4 = 3+e by omega]
    exact Grosu.disk_count _ _
  | succ t =>
    intro c xs leg all
    have line := fourLine t c xs leg all
    have eq := four_deficit_exact t
    have mul (n : Nat) : 2^(t+3)*n = 4*(2^(t+1)*n) := by
      rw [show t+3=t+1+2 by omega,Nat.pow_add,show 2^2=4 by decide]
      ac_rfl
    change (costFour (t+3) + 2^(t+3)*e + 10)/4 ≤ xs.length
    change 2^(t+1)*(tri (t+3)+e) ≤ xs.length + fourDeficit t at line
    rw [Nat.mul_add] at line
    rw [mul] at eq ⊢
    omega

theorem widthFour (l : Nat) : width 1 l = l+1 := by
  have h := next_start 1 l
  rw [startFour,startFour,tri_succ,Nat.add_assoc] at h
  exact (Nat.add_left_cancel h).symm

theorem costFour_eq (l e : Nat) (room : e ≤ width 1 l) :
    cost 1 l e = frameFour (start 1 l+e) := by
  rw [widthFour] at room
  rw [cost,baseFour,startFour,four_level l e room]

theorem fourCell (n : Nat) : ∃ l e, n = tri l + e ∧ e < l+1 := by
  induction n with
  | zero => exact ⟨0,0,rfl,by decide⟩
  | succ n ih =>
    obtain ⟨l,e,eq,room⟩ := ih
    by_cases full : e = l
    · refine ⟨l+1,0,?_,by omega⟩
      rw [tri_succ]; omega
    · exact ⟨l,e+1,by omega,by omega⟩

theorem four_grosu (n : Nat) (hn : 3 ≤ n) :
    EssentialLowerBound n 4 ((frameFour n+7)/4) ∧
    ChangingPath n 4 ((frameFour n+7)/4) ∧ (frameFour n+7) % 4 = 0 := by
  obtain ⟨l,e,eq,room⟩ := fourCell n
  have hi : 2 ≤ l := by
    by_cases le : l ≤ 1
    · have a := tri_mono le
      change tri l ≤ 1 at a
      omega
    · omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 2 t] at eq room
  rw [← startFour] at eq
  subst n
  rw [← widthFour] at room
  have room := Nat.le_of_lt room
  rw [← costFour_eq _ _ room]
  have lower := four_lower t e
  obtain ⟨f,upper,bound⟩ := essential_frame_upper 1 t e room
  have pay := upper.lower_le (⟨0,by decide⟩ : Fin 4) lower
  have eq : (cost 1 (t+2) e + 7)/4 = f := by omega
  have ceil : (cost 1 (t+2) e + 7)/4 = (cost 1 (t+2) e + 10)/4 := by omega
  exact ⟨ceil.symm ▸ lower,eq.symm ▸ upper,by omega⟩

theorem four_distance (n : Nat) : distance 1 n = frameFour n := by
  obtain ⟨l,e,h,room⟩ := fourCell n
  cases l with
  | zero =>
    change n = 0+e at h
    obtain ⟨j,s,eq,fit,dist⟩ := optimal_through_pairs 1 n
      (by change n ≤ 6; omega)
    exact dist.trans ((costFour_eq _ _ fit).trans (congrArg frameFour eq.symm))
  | succ t =>
    rw [← startFour] at h
    subst n
    rw [← widthFour] at room
    have room := Nat.le_of_lt room
    rw [← costFour_eq _ _ room]
    exact tower_of_sharp_essential 1 t e _ room (four_lower t e) (by omega)

theorem four_tower (n : Nat) : TowerLowerBound n 4 (frameFour n) := by
  rw [← four_distance]; exact tower_lower 1 n

theorem four_frame_stewart (n : Nat) :
    TowerLowerBound n 4 (frameFour n) ∧
    ∀ a b : Fin 4, Reach (n := n) (fun _ => a) (fun _ => b) (frameFour n) :=
  ⟨four_tower n,(frameFour_costs n).transfer⟩

end Hanoi.Replay

end ModHanoiReplayFourExact

section ModHanoiReplayFiveCases

/-! Five-peg arms that are already paid for by four-peg estimates.
The remaining implication is explicitly conditional. -/
namespace Hanoi.Replay
open Essential IntervalBound

variable {m a b z t : Nat} {U V : Word 5}

def target (t : Nat) := 2^(t+2)*(tri (t+3)+1)+1

def Paid (t m : Nat) (U V : Word 5) : Prop :=
  ∃ i j, ∃ X Y : Word 5, Plays i X ∧ X.Sublist U ∧ Plays j Y ∧ Y.Sublist V ∧
    2*2^(t+1)*m + X.length + Y.length ≤
      U.length + V.length + 2^(t+1)*(i+j) + target t

theorem Paid.swap (h : Paid t m U V) : Paid t m V U := by
  obtain ⟨i,j,X,Y,px,sx,py,sy,pay⟩ := h
  exact ⟨j,i,Y,X,py,sy,px,sx,by rw [Nat.add_comm j i]; omega⟩

def freeCharge (t : Nat) := 2^(t+1)*tri (t+4)
def towerCharge (t : Nat) := 2^(t+1)*(tri (t+2)+1)+1

theorem charge_sum (t : Nat) : freeCharge t + towerCharge t = target t := by
  unfold freeCharge towerCharge target
  rw [Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2,Nat.mul_assoc 2,
    tri_succ (t+3),tri_succ (t+2)]
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem charge_gap (t : Nat) :
    freeCharge t + 1 = towerCharge t + 2*2^(t+1)*(t+3) := by
  unfold freeCharge towerCharge
  rw [tri_succ (t+3),tri_succ (t+2),Nat.mul_assoc 2]
  simp only [Nat.mul_add,Nat.mul_one]
  omega

def Free (t a : Nat) (U : Word 5) :=
  Score (2^(t+1)) U (2*2^(t+1)*a) (freeCharge t)

def Strong (t b : Nat) (V : Word 5) :=
  Score (2^(t+1)) V (2*2^(t+1)*b) (towerCharge t)

theorem Paid.combine (left : Free t a U) (right : Strong t b V) (sz : m ≤ a+b) :
    Paid t m U V := by
  apply pair_of_scores left right
  have fit := Nat.mul_le_mul_left (2*2^(t+1)) sz
  rw [Nat.mul_add] at fit
  have := charge_sum t
  omega

/-- At least l−1 shared disks cover the difference between the two prices. -/
theorem Paid.overlap (left : Free t a U) (right : Free t b V) (sz : m+(t+3) ≤ a+b) :
    Paid t m U V := by
  apply pair_of_scores left right
  have fit := Nat.mul_le_mul_left (2*2^(t+1)) sz
  rw [Nat.mul_add _ m _,Nat.mul_add _ a b] at fit
  have gap := charge_gap t
  have sum := charge_sum t
  omega

/-- Keeping all active disks of the second arm suffices if it contains
at most w+z exclusive disks. Its shared disks earn credit too. -/
theorem Paid.keep (left : Free t a U) (right : Plays b V)
    (sz : 2*m ≤ 2*a + b + (tri (t+2)+1)) : Paid t m U V := by
  have cost : Score (2^(t+1)) V (2^(t+1)*b) 0 := right.keep (Nat.le_refl _)
  apply pair_of_scores left cost
  have fit := Nat.mul_le_mul_left (2^(t+1)) sz
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc _ 2 a,Nat.mul_comm _ 2] at fit
  have sum := charge_sum t
  unfold towerCharge at sum
  omega

theorem Paid.keep_both (left : Plays a U) (right : Plays b V)
    (sz : 2*m ≤ a+b+2*(tri (t+3)+1)) : Paid t m U V := by
  have x : Score (2^(t+1)) U (2^(t+1)*a) 0 := left.keep (Nat.le_refl _)
  have y : Score (2^(t+1)) V (2^(t+1)*b) 0 := right.keep (Nat.le_refl _)
  apply pair_of_scores x y
  have fit := Nat.mul_le_mul_left (2^(t+1)) sz
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc _ 2 _,Nat.mul_comm _ 2] at fit
  rw [target,Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2]
  omega

/-- Necessary conditions for a failure of the two-arm estimate.
Here a and b count active disks on each arm, including shared disks. -/
structure Remaining (t m a b z : Nat) : Prop where
  union : a+b = m+z
  few : z ≤ t+2
  large : 2*(tri (t+3)+1)+z < m
  left : tri (t+2)+1+2*z < a
  right : tri (t+2)+1+2*z < b

theorem remaining {P Q : Fin 5} (left : Plays a U) (right : Plays b V)
    (offL : Avoids P U) (offR : Avoids Q V) (sz : a+b = m+z)
    (fail : ¬Paid t m U V) : Remaining t m a b z := by
  have L : Free t a U := freeFourOff t left offL
  have R : Free t b V := freeFourOff t right offR
  refine ⟨sz,?_,?_,?_,?_⟩
  · exact Nat.le_of_not_gt (fun h => fail (.overlap L R (by omega)))
  · exact Nat.lt_of_not_le (fun h => fail (.keep_both left right (by omega)))
  · exact Nat.lt_of_not_le (fun h => fail (.swap (.keep R left (by omega))))
  · exact Nat.lt_of_not_le (fun h => fail (.keep L right (by omega)))

/-- The outstanding cases of the five-peg inequality. -/
def RemainingFive : Prop :=
  ∀ (t : Nat) {m : Nat} (c : Board m 5) (xs ys : List (Move m 5)) (P Q : Fin 5),
    P ≠ Q → LegalPath c xs → LegalPath c ys → Avoids P (word c xs) → Avoids Q (word c ys) →
    (∀ i, Visits xs i ∨ Visits ys i) →
    Remaining t m (count (Visits xs)) (count (Visits ys))
      (count (fun i => Visits xs i ∧ Visits ys i)) → Paid t m (word c xs) (word c ys)

theorem RemainingFive.sufficesForQ (h : RemainingFive) : QFive := by
  intro t m c xs ys P Q ne lx ly ax ay seen
  have paid : Paid t m (word c xs) (word c ys) := by
    apply Classical.byContradiction
    intro fail
    exact fail (h t c xs ys P Q ne lx ly ax ay seen
      (remaining (active c xs lx) (active c ys ly) ax ay (count_union seen) fail))
  simpa only [Paid,length_word,target] using paid

end Hanoi.Replay

end ModHanoiReplayFiveCases

section ModHanoiReplayClip

/-! Replaying groups with different starting times. -/
namespace Hanoi.Replay
open Essential GrosuCut FrameLevels IntervalBound

variable {p n r : Nat}

theorem high_append (r : Nat) (c : Board n p) (xs ys : List (Move n p)) :
    high r c (xs ++ ys) = high r c xs ++ high r (run c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp [high,run,ih]; split <;> rfl

theorem high_idle (r : Nat) (c : Board n p) (xs : List (Move n p))
    (idle : ∀ i : Fin n, r ≤ i.val → ¬Visits xs i) : high r c xs = [] := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    have lo : a.1.val < r :=
      Nat.lt_of_not_le (fun ge => idle _ ge ⟨_,List.mem_cons_self,rfl⟩)
    rw [high,ite_eq_left lo]
    exact ih _ (fun i ge v => idle i ge ((visits_cons ..).mpr (.inr v)))

def Saves (n : Nat) (w : Word p) (d : Nat) : Prop :=
  ∃ V, Plays n V ∧ V.Sublist w ∧ V.length + d ≤ w.length

theorem Saves.mono {w v : Word p} {d : Nat} (s : Saves n w d) (inc : w.Sublist v) :
    Saves n v d := by
  obtain ⟨U,pU,sub,h⟩ := s
  exact ⟨U,pU,sub.trans inc,Nat.le_trans h inc.length_le⟩

/-- The low group starts after xs. The upper group starts after xs++ys.
The saved moves are all of xs and just the upper moves in ys. -/
theorem clip (hr : r ≤ n) (c : Board n p) (xs ys zs : List (Move n p))
    (leg : LegalPath c (xs ++ ys ++ zs)) (lo : Covers r (ys ++ zs))
    (hi : ∀ i : Fin n, r ≤ i.val → Visits zs i) :
    Saves n (word c (xs ++ ys ++ zs)) (xs.length + (high r (run c xs) ys).length) := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  rw [List.append_assoc] at leg ⊢
  have arm := ((legalPath_append ..).mp leg).2
  obtain ⟨bs,hb,eq,h⟩ := projectUpper r _ _ ((legalPath_append ..).mp arm).2
  have play : Plays m (high r (run (run c xs) ys) zs) :=
    ⟨_,bs,hb,fun i => h i (hi _ (Nat.le_add_right ..)),eq⟩
  obtain ⟨V,hv,sub,len⟩ := reinsert r _ _ arm lo
    (by rw [high_append]; exact List.sublist_append_right ..) play
  rw [high_append,List.length_append,List.length_append] at len
  refine ⟨V,hv,?_,?_⟩
  · rw [word_append]; exact sub.trans (List.sublist_append_right ..)
  · rw [length_word,List.length_append,List.length_append]; omega


theorem AtPeg.final (c : Board n p) (xs : List (Move n p)) (i : Fin n) :
    AtPeg c xs i (run c xs i) := ⟨xs,[],by simp,rfl⟩

theorem AtPeg.suffix {c : Board n p} {xs ys : List (Move n p)} {i : Fin n} {P : Fin p}
    (h : AtPeg (run c xs) ys i P) : AtPeg c (xs++ys) i P := by
  obtain ⟨us,vs,eq,e⟩ := h
  exact ⟨xs++us,vs,by simp [eq],by rw [run_append,e]⟩

theorem AtPeg.front {c : Board n p} {xs : List (Move n p)} {i : Fin n} {P : Fin p}
    (h : AtPeg c xs i P) (ys : List (Move n p)) : AtPeg c (xs++ys) i P := by
  obtain ⟨us,vs,eq,e⟩ := h
  exact ⟨us,vs++ys,by simp [eq],e⟩

theorem AtPeg.split {c : Board n p} {xs ys : List (Move n p)} {i : Fin n} {P : Fin p}
    (h : AtPeg c (xs++ys) i P) : AtPeg c xs i P ∨ AtPeg (run c xs) ys i P := by
  obtain ⟨us,vs,eq,e⟩ := h
  rcases List.append_eq_append_iff.mp eq with ⟨bs,rfl,rfl⟩ | ⟨bs,rfl,rfl⟩
  · right; exact ⟨bs,_,rfl,by rwa [← run_append]⟩
  · left; exact ⟨_,bs,rfl,e⟩

theorem AtPeg.start_of_idle {c : Board n p} {xs : List (Move n p)} {i : Fin n} {P : Fin p}
    (h : AtPeg c xs i P) (idle : ¬Visits xs i) : c i = P := by
  obtain ⟨us,vs,rfl,eq⟩ := h
  rw [visits_append] at idle
  rw [run_stationary c i us (fun m hm e => idle (.inl ⟨m,hm,e⟩))] at eq
  exact eq

theorem AtPeg.activation {c : Board n p} {xs : List (Move n p)} {i j : Fin n} {P : Fin p}
    (h : AtPeg c xs j P) (leg : LegalPath c xs) (lt : i < j)
    (v : Visits xs j) (endAt : run c xs i = P) : Visits xs i := by
  apply Classical.byContradiction
  intro idle
  have b := barrier i j lt c xs leg idle
  have eq : c i = P := (run_stationary c i xs (fun a ha e => idle ⟨a,ha,e⟩)).symm.trans endAt
  obtain ⟨us,vs,rfl,e⟩ := h
  have sep := blocked_larger_stays_off c lt us ((legalPath_append ..).mp leg).1
    (fun m hm e => idle ⟨m,List.mem_append_left _ hm,e⟩) (fun z => b.1 z v)
  exact sep (e.trans eq.symm)

theorem high_length (r : Nat) (c : Board n p) (xs : List (Move n p)) :
    (high r c xs).length = xs.countP (fun a => decide (r ≤ a.1.val)) := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : r ≤ a.1.val
    · simp [high,h,Nat.not_lt_of_le h,ih]
    · simp [high,h,Nat.lt_of_not_le h,ih]

/-- Three-peg price of a selected set of upper disks avoiding one peg. -/
theorem upperTransfer {k : Nat} (r : Nat) (f : Fin k → Fin n)
    (ord : ∀ i j, i < j → f i < f j) (large : ∀ i, r ≤ (f i).val)
    (c : Board n 4) (xs : List (Move n 4)) (leg : LegalPath c xs)
    (P L : Fin 4) (pl : P ≠ L)
    (init : ∀ i, c (f i) = P) (off : ∀ i, ¬AtPeg c xs (f i) L)
    (endAt : ∃ T, T ≠ P ∧ ∀ i, run c xs (f i) = T) :
    2^k - 1 ≤ (high r c xs).length := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    obtain ⟨T,tp,last⟩ := endAt
    have tl : T ≠ L := fun e => off 0 ⟨xs,[],by simp,(last _).trans e⟩
    have safe : Throughout (fun b => ∀ i, (b ∘ f) i ≠ L) c xs :=
      throughout_of_prefixes _ _ (fun us vs e i bad => off i ⟨us,vs,e,bad⟩)
    obtain ⟨ys,ly,runY,lenY,keep⟩ := project_selected_throughout f ord
      (fun i => decide (r ≤ i.val)) (fun i => by simp [large]) c xs leg
      (fun b => ∀ i, b i ≠ L) safe
    obtain ⟨zs,lz,runZ,lenZ,_⟩ := replay id (fun _ _ lt => lt) (· ≠ L)
      (omitPeg L) (fun _ _ => omit_inj) _ _ ly keep
    rw [runY] at runZ
    have start : omitPeg L ∘ (c ∘ f) ∘ id = fun _ => omitPeg L P := by
      funext i; simp [init]
    have finish : omitPeg L ∘ (run c xs ∘ f) ∘ id = fun _ => omitPeg L T := by
      funext i; simp [last]
    rw [start] at lz runZ
    rw [finish] at runZ
    have lb := three_tower _ _ _ (fun eq => tp (omit_inj tl pl eq.symm)) zs lz runZ
    rw [high_length]; omega

theorem lowClear (t : Nat) (P : Fin 4) (d : Fin n) (xs : List (Move n 4)) (B : Fin 4)
    (leg : LegalPath (fun _ => P) (xs ++ [(d,B)])) :
    2^(t+1)*(d.val+1) ≤ xs.length + 2^(t+1)*(tri (t+1)+1) := by
  let f : Fin (d.val+1) → Fin n := Fin.castLE d.isLt
  have vis : Visits ([] ++ (xs ++ [(d,B)])) (f (Fin.last d.val)) :=
    ⟨(d,B),by simp,rfl⟩
  have cost := tower_at_visit f (fun _ _ lt => lt) _ [] (xs ++ [(d,B)]) leg vis P (Reach.refl _) (four_tower _)
  simp only [List.length_nil,List.length_append,List.length_cons] at cost
  have line := four_support (t+2) (d.val+1)
  rw [costFour_succ,tri_succ (t+1),Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2,
    Nat.mul_comm (t+1) (2*2^(t+1))] at line
  simp only [Nat.mul_assoc,Nat.mul_add,Nat.mul_one] at line ⊢
  omega

theorem clip_price (t k r a b : Nat)
    (lo : 2^(t+1)*r ≤ a + 2^(t+1)*(tri (t+1)+1)) (hi : 2^k-1 ≤ b) :
    2^(t+1)*(r+k+2) ≤ a+b+towerCharge t := by
  have pow := three_support (t+1) k
  have := Nat.two_pow_pos (t+1)
  have pos := Nat.two_pow_pos k
  rw [towerCharge,tri_succ (t+1)]
  simp only [Nat.mul_add,Nat.mul_one] at lo pow ⊢
  omega

theorem saved_strong {t d : Nat} {W : Word 5} (s : Saves n W d)
    (le : 2^(t+1)*n ≤ d+towerCharge t) : Strong t n W := by
  obtain ⟨V,h,sub,len⟩ := s
  exact ⟨n,V,h,sub,by rw [Nat.mul_assoc]; omega⟩

/-- Existence of a top index plus one, including the empty choice. -/
theorem topRank (k : Nat) (A : Fin n → Prop) :
    ∃ r, r ≤ k ∧ (∀ i : Fin n, r ≤ i.val → i.val < k → ¬A i) ∧
      (r = 0 ∨ ∃ i : Fin n, r = i.val+1 ∧ A i) := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,fun _ _ h => by omega,.inl rfl⟩
  | succ k ih =>
    by_cases hit : ∃ i : Fin n, i.val = k ∧ A i
    · obtain ⟨i,eq,h⟩ := hit
      exact ⟨_,Nat.le_refl _,fun _ l u => by omega,.inr ⟨i,by omega,h⟩⟩
    · obtain ⟨r,hr,maxr,w⟩ := ih
      refine ⟨r,by omega,?_,w⟩
      intro i lo hi v
      by_cases e : i.val = k
      · exact hit ⟨i,e,v⟩
      · exact maxr i lo (by omega) v

/-- Split the initial segment before the first move of m at a lower bottom d, or
use the empty initial segment if the lower group is empty. -/
theorem lowStart (t : Nat) (P L : Fin 4) (pl : P ≠ L) (m : Fin n)
    (xs ys : List (Move n 4)) (r : Nat) (hr : r ≤ m.val)
    (leg : LegalPath (fun _ => P) (xs ++ ys))
    (clear : ∀ i, i < m → run (fun _ => P) xs i ≠ P)
    (hit : r = 0 ∨ ∃ i : Fin n, r = i.val+1 ∧ AtPeg (fun _ => P) (xs++ys) i L) :
    ∃ as bs, xs = as ++ bs ∧
       2^(t+1)*r ≤ as.length + 2^(t+1)*(tri (t+1)+1) ∧
       high r (fun _ => P) as = [] ∧
       ∀ i : Fin n, i.val < r →
         Visits (bs ++ ys) i ∨ ∃ d, i < d ∧ Visits (bs ++ ys) d ∧
           AtPeg (run (fun _ => P) as) (bs++ys) d L := by
  rcases hit with rfl | ⟨d,rfl,dl⟩
  · exact ⟨[],xs,rfl,by simp,rfl,fun i hi => by omega⟩
  have seen : Visits xs d := by
    apply Classical.byContradiction
    intro no
    exact clear d (by omega) (run_stationary _ d xs (fun m hm e => no ⟨m,hm,e⟩))
  obtain ⟨as,D,bs,rfl,idle⟩ := first_disk_move d xs seen
  have before := ((legalPath_append ..).mp leg).1
  have la := ((legalPath_append ..).mp before).1
  have cut : LegalPath (fun _ => P) (as ++ [(d,D)]) :=
    ((legalPath_append _ (as ++ [(d,D)]) bs).mp (by simpa using before)).1
  have v : Visits (((d,D)::bs) ++ ys) d := ⟨_,List.mem_cons_self,rfl⟩
  refine ⟨as,(d,D)::bs,rfl,lowClear t P d as D cut,?_,?_⟩
  · apply high_idle
    intro i hi
    exact (barrier d i (by omega) _ _ la (fun ⟨a,h,e⟩ => idle a h e)).1 rfl
  · intro i hi
    by_cases eq : i = d
    · subst i; exact .inl v
    · rw [List.append_assoc] at dl
      exact .inr ⟨d,by omega,v,dl.split.resolve_left (fun earlier =>
        pl (earlier.start_of_idle (fun ⟨a,h,e⟩ => idle a h e)))⟩

theorem highClear (m : Fin n) (r : Nat) (hr : r ≤ m.val)
    (P L D : Fin 4) (pl : P ≠ L) (pd : P ≠ D) (dl : D ≠ L)
    (xs : List (Move n 4)) (leg : LegalPath (fun _ => P) xs)
    (clear : ∀ i, i < m → run (fun _ => P) xs i ≠ P ∧ run (fun _ => P) xs i ≠ D)
    (off : ∀ i : Fin n, r ≤ i.val → i.val < m.val → ¬AtPeg (fun _ => P) xs i L) :
    2^(m.val-r)-1 ≤ (high r (fun _ => P) xs).length := by
  let f : Fin (m.val-r) → Fin n := fun i => ⟨r+i.val,by omega⟩
  have large (i) : r ≤ (f i).val := Nat.le_add_right ..
  have lt (i) : f i < m := by simp [Fin.lt_def,f]; omega
  have ord : ∀ i j, i < j → f i < f j := by simp [Fin.lt_def,f]
  apply upperTransfer r f ord large _ _ leg P L pl (fun _ => rfl)
    (fun i => off _ (large i) (lt i))
  by_cases pos : 0 < m.val-r
  · let z : Fin (m.val-r) := ⟨0,pos⟩
    have safe (i) : run (fun _ => P) xs (f i) ≠ L :=
      fun e => off _ (large i) (lt i) ⟨xs,[],by simp,e⟩
    have a := clear _ (lt z)
    refine ⟨_,a.1,?_⟩
    intro i
    have b := clear _ (lt i)
    have hz := safe z
    have hi := safe i
    omega
  · exact ⟨D,pd.symm,fun i => by have := i.isLt; omega⟩

/-- The primary target is the first destination of m if that destination
is available at the end. Otherwise use the final peg of m. The secondary
target is distinct from this first destination in both cases. -/
theorem twoTargets (P X D T : Fin 4) (px : P ≠ X) (pd : P ≠ D)
    (tp : T ≠ P) (tx : T ≠ X) :
    ∃ R L, P ≠ L ∧ D ≠ L ∧ (R = D ∨ R = T) ∧
      ∀ a : Fin 4, a ≠ P → a ≠ X → a = R ∨ a = L := by
  have spare (b : Fin 4) (bp : b ≠ P) (bx : b ≠ X) :
      ∃ L : Fin 4, L ≠ P ∧ L ≠ X ∧ L ≠ b := by
    by_cases h0 : (0 : Fin 4) ≠ P ∧ (0 : Fin 4) ≠ X ∧ (0 : Fin 4) ≠ b
    · exact ⟨0,h0⟩
    by_cases h1 : (1 : Fin 4) ≠ P ∧ (1 : Fin 4) ≠ X ∧ (1 : Fin 4) ≠ b
    · exact ⟨1,h1⟩
    by_cases h2 : (2 : Fin 4) ≠ P ∧ (2 : Fin 4) ≠ X ∧ (2 : Fin 4) ≠ b
    · exact ⟨2,h2⟩
    exact ⟨3,by omega⟩
  by_cases dx : D = X
  · obtain ⟨L,lp,lx,lt⟩ := spare T tp tx
    exact ⟨T,L,lp.symm,by omega,.inr rfl,fun _ _ _ => by omega⟩
  · obtain ⟨L,lp,lx,ld⟩ := spare D pd.symm dx
    exact ⟨D,L,lp.symm,ld.symm,.inl rfl,fun _ _ _ => by omega⟩

/-- At a clearing, keep the first move of the original tower bottom b.
The next largest disk m determines the primary target. It does not have
to stay there, since its arrival already forces the required activity. -/
theorem clearing_save (t : Nat) (P X : Fin 4) (b m : Fin n)
    (hb : b.val+1=n) (hm : m.val+1=b.val) (xs : List (Move n 4))
    (leg : LegalPath (fun _ => P) (xs ++ [(b,X)]))
    (idle : ∀ a ∈ xs, a.1 ≠ b) :
    ∃ d, Saves n (word (fun _ => P) (xs ++ [(b,X)])) d ∧
      2^(t+1)*n ≤ d + towerCharge t := by
  let c : Board n 4 := fun _ => P
  have ⟨lx,last⟩ := (legalPath_append c xs [(b,X)]).mp leg
  have old : run c xs b = P := run_stationary c b xs idle
  have px : P ≠ X := old ▸ last.1.1
  have clear (i) (lt : i < b) : run c xs i ≠ P ∧ run c xs i ≠ X := by
    rw [← old]; exact last.1.2 i lt
  have vm : Visits xs m := by
    apply Classical.byContradiction
    intro fixed
    exact (clear m (by omega)).1 (run_stationary _ m xs (fun a ha e => fixed ⟨a,ha,e⟩))
  obtain ⟨us,D,vs,rfl,fix⟩ := first_disk_move m xs vm
  let ys := (m,D)::vs
  obtain ⟨lu,ly⟩ := (legalPath_append c us ys).mp lx
  have stay : run c us m = P := run_stationary c m us fix
  have pd : P ≠ D := stay ▸ ly.1.1
  have cm (i) (lt : i < m) : run c us i ≠ P ∧ run c us i ≠ D := by
    rw [← stay]; exact ly.1.2 i lt
  obtain ⟨R,L,pl,dl,whereR,targets⟩ := twoTargets P X D _ px pd
    (clear m (by omega)).1 (clear m (by omega)).2
  have onR : AtPeg (run c us) ys m R := by
    rcases whereR with rfl | rfl
    · exact ⟨[(m,R)],vs,rfl,by simp [run,place]⟩
    · rw [run_append]; exact AtPeg.final _ _ _
  have moved : Visits ys m := ⟨_,List.mem_cons_self,rfl⟩
  obtain ⟨r,hr,off,hit⟩ := topRank m.val (fun i => AtPeg c (us++ys) i L)
  obtain ⟨as,bs,eq,start,empty,covered⟩ := lowStart t P L pl m us ys r hr lx
    (fun i lt => (cm i lt).1) hit
  have highPay := highClear m r hr P L D pl pd dl us lu cm
    (fun i ge lt v => off i ge lt (v.front ys))
  change 2^(m.val-r)-1 ≤ (high r c us).length at highPay
  rw [eq,high_append,show high r c as = [] from empty,List.nil_append] at highPay
  have pay := clip_price t _ _ _ _ start highPay
  rw [show r+(m.val-r)+2 = n by omega] at pay
  have cover (i) (lt : i < b) :
      run c (us++ys) i = R ∨ run c (us++ys) i = L :=
    targets _ (clear i lt).1 (clear i lt).2
  have activeHi (i : Fin n) (ge : r ≤ i.val) : Visits (ys ++ [(b,X)]) i := by
    rw [visits_append]
    by_cases eqb : i = b
    · exact .inr ⟨_,List.mem_cons_self,eqb.symm⟩
    by_cases eqm : i = m
    · exact .inl (eqm.symm ▸ moved)
    have atR := (cover i (by omega)).resolve_right
      (fun atL => off i ge (by omega) ⟨_,[],by simp,atL⟩)
    rw [run_append] at atR
    exact .inl (onR.activation ly (by omega) moved atR)
  have actLo : Covers r (bs ++ (ys ++ [(b,X)])) := by
    intro i hi
    rw [← List.append_assoc,visits_append]
    left
    rcases covered i hi with vi | ⟨d,lt,vd,seen⟩
    · exact vi
    have endAt := cover i (by omega)
    have l : LegalPath c (us++ys) := lx
    rw [eq,List.append_assoc] at l endAt
    rw [run_append] at endAt
    have tail := ((legalPath_append ..).mp l).2
    rcases endAt with atR | atL
    · rw [eq,run_append] at onR
      exact onR.suffix.activation tail (by omega) ((visits_append ..).mpr (.inr moved)) atR
    · exact seen.activation tail lt vd atL
  have join : (us++ys) ++ [(b,X)] = as ++ bs ++ (ys ++ [(b,X)]) := by
    rw [eq,List.append_assoc (as ++ bs)]
  change LegalPath c ((us++ys) ++ [(b,X)]) at leg
  change ∃ d, Saves n (word c ((us++ys) ++ [(b,X)])) d ∧ _
  rw [join] at leg ⊢
  exact ⟨_,clip (by omega) c as bs _ leg actLo activeHi,pay⟩

theorem towerFour (t : Nat) {A : Fin 4} {W : Word 4} (h : Tower n A W) :
    Score (2^(t+1)) W (2*2^(t+1)*n) (towerCharge t) := by
  obtain ⟨xs,leg,all,inc⟩ := h
  apply Score.mono _ inc
  match n with
  | 0 => exact Score.empty (by simp)
  | 1 =>
    have bound : 2^(t+1) ≤ towerCharge t := by
      rw [towerCharge,Nat.mul_add,Nat.mul_one]; omega
    exact Plays.keep (n := 1) ⟨_,xs,leg,all,rfl⟩ (by rw [Nat.mul_one,Nat.mul_one]; omega)
  | k+2 =>
    let b := Fin.last (k+1)
    let m : Fin (k+2) := ⟨k,by omega⟩
    obtain ⟨us,X,vs,rfl,idle⟩ := first_disk_move b xs (all b)
    rw [List.append_cons] at leg ⊢
    obtain ⟨d,saved,pay⟩ := clearing_save t A X b m rfl rfl us ((legalPath_append ..).mp leg).1 idle
    rw [word_append]
    obtain ⟨V,hv,sub,len⟩ := saved.mono (List.sublist_append_left _ (word (run (fun _ => A) (us ++ [(b,X)])) vs))
    change 2^(t+1)*(k+2) ≤ d + towerCharge t at pay
    exact ⟨k+2,V,hv,sub,by rw [Nat.mul_assoc]; simp only [List.length_append,length_word] at len ⊢; omega⟩

theorem towerFourOff (t : Nat) {P A : Fin 5} {W : Word 5}
    (h : Tower n A W) (off : Avoids P W) : Strong t n W := by
  obtain ⟨V,hv,sub⟩ := h.shrink off
  exact ((towerFour t hv).map _ (fun _ _ => lift_inj P)).mono sub

end Hanoi.Replay

end ModHanoiReplayClip

section ModHanoiReplayPrefix

/-! A first edge and a short three-peg preparation may be charged
without making either available to the replay. -/
namespace Hanoi.Replay
open Essential FrameLevels IntervalBound

variable {p n m t : Nat} {W : Word p}

theorem Plays.tail_active {a : Edge p} (h : Plays n (a::W)) :
    ∃ k, n ≤ k+1 ∧ Plays k W := by
  obtain ⟨c,xs,leg,all,eq⟩ := h
  cases xs with
  | nil => simp [word] at eq
  | cons b xs =>
    rw [word,List.cons.injEq] at eq
    have union := count_union (A := Visits xs) (B := Visits [b]) (fun i =>
      ((visits_cons ..).mp (all i)).elim (fun e => .inr ⟨_,List.mem_cons_self,e⟩) Or.inl)
    have size := (active c [b] ⟨leg.1,trivial⟩).size
    rw [length_word,List.length_singleton] at size
    exact ⟨_,by omega,eq.2 ▸ active _ _ leg.2⟩

theorem three_off_line {P : Fin 4} {U : Word 4}
    (play : Plays n U) (off : Avoids P U) (t : Nat) :
    2^(t+1)*n + 1 ≤ U.length + 2^(t+1)*(t+2) := by
  obtain ⟨V,pv,rfl⟩ := play.shrink off
  have h := Support.play (threeLine t) pv
  rw [List.length_map,← three_exact]
  omega

private theorem prep_size {a : Edge 4} {P : Fin 4} {U V : Word 4}
    (play : Plays n U) (pre : U <+: a::V) (away : Avoids P V)
    (len : V.length < 2^(t+2)) : n ≤ t+4 := by
  cases U with
  | nil => have := play.size; simp at this; omega
  | cons b U =>
    have sub := (List.cons_prefix_cons.mp pre).2
    obtain ⟨k,hi,rest⟩ := play.tail_active
    have h := three_off_line rest (away.sub sub.sublist) t
    have bound := sub.length_le
    rw [Nat.pow_succ 2 (t+1)] at len
    by_cases large : t+4 ≤ k
    · have mul := Nat.mul_le_mul_left (2^(t+1)) large
      rw [show t+4=t+2+2 from rfl,Nat.mul_add] at mul
      omega
    · omega

private theorem tri_limit (t : Nat) : tri (t+4) ≤ 2^(t+4) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have room : t+5 ≤ tri (t+4) := by
      have h := tri_mono (show 1 ≤ t+3 by omega)
      change 1 ≤ tri (t+3) at h
      rw [tri_succ (t+3)]; omega
    change tri (t+4+1) ≤ 2^(t+4+1)
    rw [tri_succ (t+4),Nat.pow_succ 2 (t+4)]
    omega

private theorem tri_grows (t : Nat) : 2*t+5 ≤ tri (t+3) := by
  induction t with
  | zero => decide
  | succ t ih =>
    change 2*(t+1)+5 ≤ tri (t+3+1)
    rw [tri_succ]; omega

private theorem boundary (t : Nat) :
    2^(t+1)*tri (t+4) ≤ 2^(tri (t+3)-2)+(t+4) := by
  cases t with
  | zero => decide
  | succ t =>
    have exp : (t+1+1)+(t+1+4) ≤ tri (t+1+3)-2 := by
      change _ ≤ tri (t+3+1)-2
      rw [tri_succ]; have := tri_grows t; omega
    have cost := Nat.mul_le_mul_left (2^(t+1+1)) (tri_limit (t+1))
    rw [← Nat.pow_add] at cost
    exact Nat.le_trans (Nat.le_trans cost (Nat.pow_le_pow_right (by decide) exp)) (Nat.le_add_right ..)

/-- Even allowing a different disk assignment in the initial segment, the
three-peg suffix is long enough if the right arm crosses the boundary. -/
private theorem beyond (t n c m L : Nat) (big : tri (t+4) ≤ n)
    (split : m+c=n) (few : c ≤ t+4)
    (line : 2^(tri (t+3)-2)*m + 1 ≤ L + 2^(tri (t+3)-2)*(tri (t+3)-1)) :
    2*2^(t+1)*n + 1 ≤ c+L + 2^(t+1)*tri (t+4) := by
  let u := tri (t+3)
  let v := tri (t+4)
  let μ := 2^(t+1)
  let B := 2^(u-2)
  have grow : 2*μ ≤ B := by
    have small : t+1+1 ≤ u-2 := by dsimp [u]; have := tri_grows t; omega
    rw [Nat.mul_comm,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) small
  have vu : v = u+(t+4) := by unfold u v; rw [tri_succ (t+3)]; omega
  have pos : 1 ≤ u := by dsimp [u]; have := tri_grows t; omega
  let a := n-v
  let b := t+4-c
  have nval : n = v+a := by unfold a v; omega
  have cval : c+b=t+4 := by unfold b; omega
  have mval : B*m = B*(u-1) + B + B*a + B*b := by
    have e : m=(u-1)+1+a+b := by omega
    rw [e,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  have step := Nat.mul_le_mul_right a grow
  have extra : b ≤ B*b := Nat.le_mul_of_pos_left b (Nat.two_pow_pos _)
  have initial : μ*v ≤ B+(t+4) := boundary t
  change B*m+1 ≤ L+B*(u-1) at line
  change 2*μ*n + 1 ≤ c+L + μ*v
  rw [nval,Nat.mul_add,Nat.mul_assoc 2 μ v]
  omega

theorem prefixedFour (t : Nat) {a : Edge 4} {P : Fin 4} {U V : Word 4}
    (aug : Plays (n+1) ((a::U) ++ V)) (suffix : Plays n V)
    (away : Avoids P U) (len : U.length < 2^(t+2)) :
    Score (2^(t+1)) V (2*2^(t+1)*(n+1)) (freeCharge t + (a::U).length) := by
  by_cases small : n+1 < tri (t+4)
  · apply suffix.keep
    have fit := Nat.mul_le_mul_left (2^(t+1)) (show n+1+1 ≤ tri (t+4) by omega)
    unfold freeCharge
    rw [Nat.mul_assoc]
    simp only [Nat.mul_add,Nat.mul_one] at fit ⊢
    omega
  obtain ⟨c,xs,lx,all,eq⟩ := aug
  obtain ⟨f⟩ := fork (by decide) c xs lx all
  rw [eq] at f
  by_cases contained : f.ys.length ≤ V.length
  · have inc := suffix_trim f.suf (by rwa [length_word])
    obtain ⟨j,Z,pz,sub,pay⟩ := f.rightPrice (fourLine t) (pairFour t)
    rw [List.length_append,four_price_constant] at pay
    exact ⟨j,Z,pz,sub.trans inc.sublist,by unfold freeCharge; omega⟩
  have cost := f.len
  rw [List.length_append] at cost
  have pre : (word f.u f.xs).reverse <+: a::U := by
    have h := f.pre.reverse
    rw [List.reverse_append] at h
    have fit : (word f.u f.xs).reverse.reverse.length ≤ (a::U).reverse.length := by
      simp only [List.length_reverse,length_word]; omega
    simpa only [List.reverse_reverse] using (suffix_trim h fit).reverse
  have short := prep_size (active _ _ f.left).reverse pre away len
  have size := (active _ _ f.left).size
  rw [length_word] at size
  obtain ⟨m,Z,sum,hz,inc,off⟩ := f.missing
  have lim := inc.length_le
  rw [length_word] at lim
  have line := three_off_line hz off (tri (t+3)-3)
  have lo := tri_grows t
  rw [show tri (t+3)-3+1=tri (t+3)-2 by omega,show tri (t+3)-3+2=tri (t+3)-1 by omega] at line
  have enough := beyond t (n+1) _ m _ (by omega) sum short line
  exact Score.empty (by unfold freeCharge; omega)

theorem Plays.omit {k : Nat} {P : Fin (k+2)} {U : Word (k+2)} (play : Plays n U)
    (off : Avoids P U) : Plays n (U.map (renameEdge (omitPeg P))) := by
  obtain ⟨c,xs,hx,all,rfl⟩ := play
  obtain ⟨ys,ly,_,eq,v⟩ := relabel (omitPeg P) (· ≠ P) (fun _ _ => omit_inj)
    c xs hx (fun i => off.start (all i)) off.dests
  exact ⟨_,ys,ly,fun i => v i (all i),eq⟩

theorem Avoids.mapOmit {k : Nat} {P Q : Fin (k+2)} {U : Word (k+2)}
    (away : Avoids P U) (off : Avoids Q U) (ne : P ≠ Q) :
    Avoids (omitPeg P Q) (U.map (renameEdge (omitPeg P))) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have l : omitPeg P a.1 ≠ omitPeg P Q :=
    fun h => (off a ha).1 (omit_inj (away a ha).1 ne.symm h)
  have r : omitPeg P a.2 ≠ omitPeg P Q :=
    fun h => (off a ha).2 (omit_inj (away a ha).2 ne.symm h)
  unfold renameEdge edge
  split <;> simp only <;> omega

/-- Form needed for a single extra bottom move followed by the reverse
of a three-peg gathering. Only the suffix can be used for the replay. -/
theorem prefixedFive (t : Nat) {a : Edge 5} {P Q : Fin 5} {U V : Word 5}
    (aug : Plays (n+1) ((a::U) ++ V)) (suffix : Plays n V) (ne : P ≠ Q)
    (off : Avoids P ((a::U) ++ V)) (away : Avoids Q U) (len : U.length < 2^(t+2)) :
    Score (2^(t+1)) V (2*2^(t+1)*(n+1)) (freeCharge t + (a::U).length) := by
  have su := off.sub (List.sublist_append_right ..)
  have pr := off.sub ((List.Sublist.cons a (List.Sublist.refl U)).trans
    (List.sublist_append_left ..))
  have path := aug.omit off
  rw [List.map_append,List.map_cons] at path
  have price := prefixedFour t path (suffix.omit su) (pr.mapOmit away ne)
    (by rwa [List.length_map])
  have restored := price.map (liftPeg P) (fun _ _ => lift_inj P)
  obtain ⟨c,xs,_,_,rfl⟩ := suffix
  rw [su.restore,List.length_cons,List.length_map] at restored
  exact restored

end Hanoi.Replay

end ModHanoiReplayPrefix
