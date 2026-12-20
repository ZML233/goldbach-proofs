import Conjectures.ArxivProblems.FrameStewart.ReplayGeom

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

section ModHanoiReplayEvents

/-! Events of the high disks. A stationary low disk outside the two
forbidden pegs leaves just one pair of pegs available to the high disks. -/
namespace Hanoi.Replay
open Essential

variable {n r s : Nat} {P Q I : Fin 5} {c : Board n 5}
  {xs ys : List (Move n 5)} {B : Fin n → Prop}

theorem Avoids.parts {p : Nat} {A : Fin p} {U V : Word p} (h : Avoids A (U++V)) :
    Avoids A U ∧ Avoids A V := ⟨h.sub (List.sublist_append_left ..),h.sub (List.sublist_append_right ..)⟩

theorem avoids_pieces (h : Avoids I (high r c xs))
    (lo : ∀ i : Fin n, i.val < r → ¬AtPeg c xs i I) : Avoids I (word c xs) := by
  induction xs generalizing c with
  | nil => simp [word,Avoids]
  | cons a xs ih =>
    have low (i : Fin n) (hi : i.val < r) : ¬AtPeg (place c a.1 a.2) xs i I :=
      fun v => lo i hi (atPeg_cons.mpr (.inr v))
    rw [word]
    simp only [high] at h
    split at h
    · rename_i lt
      have u : c a.1 ≠ I := fun e => lo _ lt (atPeg_cons.mpr (.inl e))
      have v : a.2 ≠ I := fun e => low _ lt ⟨[],xs,rfl,by simp [place,run,e]⟩
      exact (Avoids.single u v).append (ih h low)
    · have e := h.step
      exact (Avoids.single e.1.1 e.1.2).append (ih e.2 low)

theorem Focus.off {S : Fin n → Prop} {zs : List (Move (ranks S).length 5)}
    (u : Focus S (ranks S).get c xs zs) (h : Avoids I (high r c xs))
    (lo : ∀ i : Fin n, S i → i.val < r → ¬AtPeg c xs i I) :
    Avoids I (word (c ∘ (ranks S).get) zs) := by
  have miss (j) (lt : ((ranks S).get j).val < r) :
      ¬AtPeg (c ∘ (ranks S).get) zs j I :=
    fun v => lo _ ((members S _).mpr ⟨j,rfl⟩) lt ((u.obs j I).mpr v)
  by_cases ex : ∃ i : Fin n, S i ∧ r ≤ i.val
  · obtain ⟨k,_,eq⟩ := rankCut _ _ ex
    exact avoids_pieces (h.sub (u.upper r k (fun i => (eq i).mp)))
      (fun i lt => miss i (Nat.lt_of_not_le (mt (eq i).mpr (Nat.not_le_of_lt lt))))
  · apply avoids_pieces (r := (ranks S).length)
    · rw [high_empty (Nat.le_refl _)]; simp [Avoids]
    · exact fun i _ => miss i (Nat.lt_of_not_le
        (fun le => ex ⟨_,(members S _).mpr ⟨i,rfl⟩,le⟩))

theorem high_nonempty (h : Avoids I (high r c xs)) (i : Fin n) (ge : r ≤ i.val)
    (vi : Visits xs i) : c i ≠ I ∧ high r c xs ≠ [] := by
  refine ⟨?_,fun eq => high_nil eq i ge vi⟩
  induction xs generalizing c with
  | nil => simp [Visits] at vi
  | cons a xs ih =>
    simp only [high] at h
    by_cases e : i = a.1
    · subst i; rw [ite_eq_right (Nat.not_lt_of_le ge)] at h; exact h.step.1.1
    · have tail : Avoids I (high r (place c a.1 a.2) xs) := by
        split at h
        · exact h
        · exact h.step.2
      simpa [place,e] using ih tail (((visits_cons ..).mp vi).resolve_left (Ne.symm e))

theorem only_one_high (leg : LegalPath c xs)
    (qi : Q ≠ I) (pq : P ≠ Q) (pi : P ≠ I)
    (offQ : Avoids Q (high r c xs)) (offI : Avoids I (high r c xs))
    (offP : Avoids P (high r c xs))
    {j k : Fin n} (gj : r ≤ j.val) (gk : r ≤ k.val)
    (vj : Visits xs j) (vk : Visits xs k) : j = k := by
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (high_nonempty offQ j gj vj).2
  have eq := offQ _ he
  have ei := offI _ he
  have ep := offP _ he
  have lt := proper _ _ leg _ ((high_sub _ _ _).subset he)
  have cover {a} (aq : a ≠ Q) (ai : a ≠ I) (ap : a ≠ P) : a = e.1 ∨ a = e.2 :=
    fiveCover eq.1 ei.1 (Fin.ne_of_lt lt) ep.1 qi eq.2.symm pq.symm ei.2.symm pi.symm ep.2 aq ai ap
  have one : OneEdge e.1 e.2 (high r c xs) := by
    rintro ⟨a,b⟩ h
    have ab : a < b := proper _ _ leg _ ((high_sub _ _ _).subset h)
    have ha : a = e.1 ∨ a = e.2 := cover (offQ _ h).1 (offI _ h).1 (offP _ h).1
    have hb : b = e.1 ∨ b = e.2 := cover (offQ _ h).2 (offI _ h).2 (offP _ h).2
    unfold edge; rw [ite_eq_left lt]; congr 1 <;> omega
  by_cases a : j < k
  · exact False.elim (one.blocks leg gj a (one.starts gj vj) vk)
  by_cases b : k < j
  · exact False.elim (one.blocks leg gk b (one.starts gk vk) vj)
  omega

def TwoHigh (r : Nat) (xs : List (Move n 5)) : Prop :=
  ∃ j k : Fin n, r ≤ j.val ∧ r ≤ k.val ∧ j ≠ k ∧ Visits xs j ∧ Visits xs k

theorem active_outside (leg : LegalPath c xs) (qi : Q ≠ I)
    (offQ : Avoids Q (word c xs)) (offI : Avoids I (high r c xs)) (two : TwoHigh r xs)
    {i : Fin n} (low : i.val < r) (iq : c i ≠ Q) (ii : c i ≠ I) : Visits xs i := by
  apply Classical.byContradiction
  intro fixed
  obtain ⟨j,k,gj,gk,ne,vj,vk⟩ := two
  exact ne (only_one_high leg qi iq ii (offQ.sub (high_sub ..)) offI
    (locked i (Nat.le_of_lt low) c xs leg fixed) gj gk vj vk)

theorem two_of_all (big : r+2 ≤ n) (all : ∀ i : Fin n, r ≤ i.val → Visits xs i) :
    TwoHigh r xs :=
  ⟨⟨r,by omega⟩,⟨r+1,by omega⟩,Nat.le_refl _,by simp,by simp,all _ (Nat.le_refl _),all _ (by simp)⟩

theorem two_after_single (big : r+3 ≤ n) (none : ¬ TwoHigh r xs)
    (all : ∀ i : Fin n, r ≤ i.val → Visits (xs++ys) i) : TwoHigh r ys := by
  let a : Fin n := ⟨r,by omega⟩
  let b : Fin n := ⟨r+1,by omega⟩
  let d : Fin n := ⟨r+2,by omega⟩
  have ra : r ≤ a.val := Nat.le_refl _
  have rb : r ≤ b.val := by simp [b]
  have rd : r ≤ d.val := by simp [d]
  have ab : a ≠ b := by simp [a,b]
  have ad : a ≠ d := by simp [a,d]
  have bd : b ≠ d := by simp [b,d]
  have va := (visits_append ..).mp (all a ra)
  have vb := (visits_append ..).mp (all b rb)
  have vd := (visits_append ..).mp (all d rd)
  by_cases first : Visits xs a
  · exact ⟨b,d,rb,rd,bd,vb.resolve_left (fun h => none ⟨a,b,ra,rb,ab,first,h⟩),
      vd.resolve_left (fun h => none ⟨a,d,ra,rd,ad,first,h⟩)⟩
  by_cases second : Visits xs b
  · exact ⟨a,d,ra,rd,ad,va.resolve_left first,
      vd.resolve_left (fun h => none ⟨b,d,rb,rd,bd,second,h⟩)⟩
  exact ⟨a,b,ra,rb,ab,va.resolve_left first,vb.resolve_left second⟩

theorem last_step {p : Nat} {xs : List (Move n p)} (ne : xs ≠ []) :
    ∃ as a, xs = as ++ [a] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases e : xs = []
    · exact ⟨[],a,by simp [e]⟩
    · obtain ⟨as,b,eq⟩ := ih e
      exact ⟨a::as,b,by simp [eq]⟩

theorem firstAfterPair (t : Nat) (leg : LegalPath c (xs ++ ys))
    (all : ∀ i, Visits (xs++ys) i)
    (qi : Q ≠ I) (pq : P ≠ Q) (pi : P ≠ I)
    (offQ : Avoids Q (word c (xs++ys))) (offI : Avoids I (word c (xs++ys)))
    (offP : Avoids P (word c xs)) :
    Score (2^(t+1)) (word (run c xs) ys) (2*2^(t+1)*n) (2^(t+1)*(t+4)+1) := by
  by_cases nil : xs = []
  · subst xs
    have price := threeOnFive t ⟨c,ys,leg,all,rfl⟩ qi offQ offI
    exact price.weaken (by omega)
  obtain ⟨pre,a,rfl⟩ := last_step nil
  rw [word_append] at offQ offI
  have one (i : Fin n) (v : Visits (pre++[a]) i) : i = a.1 :=
    only_one_high ((legalPath_append ..).mp leg).1 qi pq pi
      (r := 0) (by rw [high_zero]; exact offQ.parts.1) (by rw [high_zero]; exact offI.parts.1)
      (by rw [high_zero]; exact offP) (Nat.zero_le _) (Nat.zero_le _) v
      ((visits_append ..).mpr (.inr ⟨_,List.mem_cons_self,rfl⟩))
  have sub : (edge (run c pre a.1) a.2 :: word (run c (pre++[a])) ys).Sublist
      (word c (pre++[a]) ++ word (run c (pre++[a])) ys) := by
    rw [word_append,List.append_assoc]
    exact List.sublist_append_right ..
  apply firstOnFive (e := edge (run c pre a.1) a.2) t _ qi (offQ.sub sub) (offI.sub sub)
  rw [List.append_assoc] at leg
  refine ⟨run c pre,a::ys,((legalPath_append ..).mp leg).2,?_,?_⟩
  · intro i
    exact (visits_cons ..).mpr (((visits_append ..).mp (all i)).imp (fun v => (one i v).symm) id)
  · rw [word,run_append]; rfl

/-- The high projection can include an initial segment using just two
pegs. Charge one unavailable letter, regardless of the segment length. -/
theorem upperLate (t : Nat) (S : Fin n → Prop) (above : ∀ i : Fin n, S i → s ≤ i.val)
    (leg : LegalPath c (xs++ys)) (seen : ∀ i, S i → Visits (xs++ys) i)
    (qi : Q ≠ I) (pq : P ≠ Q) (pi : P ≠ I) (offQ : Avoids Q (word c (xs++ys)))
    (offI : Avoids I (high r c (xs++ys)))
    (lo : ∀ i : Fin n, S i → i.val < r → ¬AtPeg c (xs++ys) i I)
    (offP : Avoids P (high s c xs)) :
    Score (2^(t+1)) (high s (run c xs) ys) (2*2^(t+1)*count S) (2^(t+1)*(t+4)+1) := by
  obtain ⟨lx,ly⟩ := (legalPath_append ..).mp leg
  obtain ⟨as,a⟩ := focusRanks S lx
  obtain ⟨bs,b⟩ := focusRanks S ly
  have h := a.append b
  have all i := h.hit i (seen _ ((members _ _).mpr ⟨i,rfl⟩))
  have only := a.upper s 0 (fun i _ => above _ ((members _ _).mpr ⟨i,rfl⟩))
  rw [high_zero] at only
  have price := firstAfterPair t h.legal all qi pq pi (offQ.sub h.letters) (h.off offI lo)
    (offP.sub only)
  rw [a.last] at price
  have inc := b.upper s 0 (fun i _ => above _ ((members _ _).mpr ⟨i,rfl⟩))
  rw [high_zero] at inc
  exact price.mono inc

theorem upperEarly (t : Nat) (S : Fin n → Prop) (above : ∀ i : Fin n, S i → s ≤ i.val)
    (leg : LegalPath c xs) (seen : ∀ i, S i → Visits xs i)
    (qi : Q ≠ I) (offQ : Avoids Q (word c xs)) (offI : Avoids I (high r c xs))
    (lo : ∀ i : Fin n, S i → i.val < r → ¬AtPeg c xs i I) :
    Score (2^(t+1)) (high s c xs) (2*2^(t+1)*count S) (2^(t+1)*(t+4)+0) := by
  obtain ⟨as,h⟩ := focusRanks S leg
  have all i := h.hit i (seen _ ((members _ _).mpr ⟨i,rfl⟩))
  have inc := h.upper s 0 (fun i _ => above _ ((members _ _).mpr ⟨i,rfl⟩))
  rw [high_zero] at inc
  exact (threeOnFive t ⟨_,_,h.legal,all,rfl⟩ qi (offQ.sub h.letters) (h.off offI lo)).mono inc

end Hanoi.Replay

end ModHanoiReplayEvents

section ModHanoiReplayRegular

/-! The mixed estimate with three or more high disks, or two high
disks when the first high move touches the original tower peg. -/
namespace Hanoi.Replay
open Essential IntervalBound GrosuCut

variable {n r t : Nat} {c : Board n 5} {us vs xs ys : List (Move n 5)}
  {a : Move n 5} {P Q I : Fin 5} {B : Fin n → Prop}

structure Stage (c : Board n 5) (us : List (Move n 5)) (a : Move n 5) (vs : List (Move n 5))
    (r : Nat) (B : Fin n → Prop) (P Q I : Fin 5) : Prop extends Mixed c (us++a::vs) r B P Q I where
  highA : r ≤ a.1.val
  prior : high r c us = []
  elig : Eligible B (fun _ => True) c us P I

def Touch (u : Board n 5) (a : Move n 5) (P : Fin 5) := u a.1 = P ∨ a.2 = P

theorem departure {i : Fin n} (init : c i = P) (final : run c xs i ≠ P) :
    ∃ ls D rs, xs = ls++(i,D)::rs ∧ (∀ m ∈ ls, m.1 ≠ i) ∧ run c ls i = P := by
  have seen : Visits xs i := by
    apply Classical.byContradiction
    intro no
    exact final ((run_stationary _ _ _ (fun a ha e => no ⟨a,ha,e⟩)).trans init)
  obtain ⟨ls,D,rs,eq,idle⟩ := first_disk_move _ _ seen
  exact ⟨ls,D,rs,eq,idle,(run_stationary _ _ _ idle).trans init⟩

theorem departure_from_visit {i : Fin n} (init : AtPeg c xs i P)
    (final : run c xs i ≠ P) :
    ∃ ls D rs, xs = ls++(i,D)::rs ∧ run c ls i = P := by
  obtain ⟨pre,tail,rfl,e⟩ := init
  rw [run_append] at final
  obtain ⟨ls,D,rs,eq,_,atP⟩ := departure e final
  exact ⟨pre++ls,D,rs,by simp [eq],by rw [run_append,atP]⟩

theorem covers_to_I (leg : LegalPath c xs) (offQ : Avoids Q (word c xs))
    (start : ∀ i, c i ≠ Q) (offI : Avoids I (high r c xs))
    (qi : Q ≠ I) (two : TwoHigh r xs) {d : Fin n} (low : d.val < r)
    (vd : Visits xs d) (endAt : AtPeg c xs d I) : Covers (d.val+1) xs := by
  intro i hi
  by_cases eq : i = d
  · subst i; exact vd
  by_cases onI : c i = I
  · apply Classical.byContradiction
    intro nv
    exact endAt.activation leg (by omega : i < d) vd
      ((run_stationary _ _ _ (fun a ha e => nv ⟨a,ha,e⟩)).trans onI) |> nv
  · exact active_outside leg qi offQ offI two (by omega) (start i) onI

theorem before_two (two : TwoHigh r ys) (xs : List (Move n 5)) : TwoHigh r (xs++ys) := by
  obtain ⟨j,k,gj,gk,ne,vj,vk⟩ := two
  exact ⟨j,k,gj,gk,ne,(visits_append ..).mpr (.inr vj),(visits_append ..).mpr (.inr vk)⟩

theorem cleanSuffix (mix : Mixed c (xs++ys) r B P Q I) :
    LegalPath (run c xs) ys ∧ Avoids Q (word (run c xs) ys) ∧
    (∀ i, run c xs i ≠ Q) ∧ Avoids I (high r (run c xs) ys) := by
  have q := mix.off
  have l := mix.locked
  rw [word_append] at q
  rw [high_append] at l
  exact ⟨((legalPath_append ..).mp mix.legal).2,q.parts.2,
    fun i => off_after q.parts.1 i (mix.off.start (mix.all i)),l.parts.2⟩

theorem clearDeparture {i : Fin n} {D : Fin 5} (t : Nat)
    (mix : Mixed c (xs++(i,D)::ys) r B P Q I) (lo : i.val < r)
    (fromP : run c xs i = P) :
    2^(t+1)*count (Ordinary B (i.val+1)) ≤
      work (Ordinary B i.val) xs + 2^(t+1)*(tri (t+1)+1) := by
  have parts := (legalPath_append ..).mp mix.legal
  have step : Legal (run c xs) (i,D) := parts.2.1
  simp only [Legal,fromP] at step
  have off := mix.off
  rw [word_append] at off
  have q := off.parts.2
  rw [word] at q
  apply Nat.le_trans (Nat.mul_le_mul_left _ (ordinary_step B i))
  exact clearPrice t parts.1 off.parts.1 _ mix.ne q.step.1.2 step.1
    (fun j hj => mix.tower j (Nat.lt_trans hj.1 lo) hj.2)
    (fun j hj => step.2 j hj.1)

namespace Stage

variable (h : Stage c us a vs r B P Q I)
include h

theorem highSeen (i : Fin n) (ge : r ≤ i.val) : Visits (a::vs) i :=
  ((visits_append ..).mp (h.all i)).resolve_left (high_nil h.prior i ge)

theorem touches (q : Fin n) (low : q.val < r)
    (away : run c us q ≠ I) (ap : run c us q ≠ P) : Touch (run c us) a P := by
  obtain ⟨leg,off,qoff,lock⟩ := cleanSuffix h.toMixed
  have lt : q < a.1 := Nat.lt_of_lt_of_le low h.highA
  have b := leg.1.2 q lt
  have diff : run c us a.1 ≠ a.2 := leg.1.1
  rw [word] at off
  rw [high,ite_eq_right (Nat.not_lt_of_le h.highA)] at lock
  have z : run c us a.1 ≠ Q ∧ a.2 ≠ Q := off.step.1
  have y : run c us a.1 ≠ I ∧ a.2 ≠ I := lock.step.1
  exact (fiveCover z.1 y.1 diff b.1.symm h.out.2.symm z.2.symm (qoff q).symm
    y.2.symm away.symm b.2.symm h.ne h.out.1.symm ap.symm).imp Eq.symm Eq.symm

theorem clearFirst (t : Nat) {q : Fin n} (low : q.val < r)
    (touch : Touch (run c us) a P) :
    2^(t+1)*count (Ordinary B (q.val+1)) ≤ us.length + 2^(t+1)*(tri (t+1)+1) := by
  have parts := (legalPath_append ..).mp h.legal
  have step : Legal (run c us) a := parts.2.1
  have off := h.off
  rw [word_append] at off
  have z := off.parts.2
  rw [word] at z
  have exist : ∃ D, D ≠ Q ∧ P ≠ D ∧ ∀ i, i < a.1 → run c us i ≠ P ∧ run c us i ≠ D := by
    rcases touch with e | e
    · subst P; exact ⟨_,z.step.1.2,step.1,step.2⟩
    · subst P; exact ⟨_,z.step.1.1,step.1.symm,fun i lt => (step.2 i lt).symm⟩
  obtain ⟨D,dq,pd,clear⟩ := exist
  have pay := clearPrice t parts.1 off.parts.1 (Ordinary B q.val) h.ne dq pd
    (fun i hi => h.tower i (Nat.lt_trans hi.1 low) hi.2)
    (fun i hi => clear i (Nat.lt_of_lt_of_le (Nat.lt_trans hi.1 low) h.highA))
  have fit := Nat.mul_le_mul_left (2^(t+1)) (ordinary_step B q)
  have le := work_le (A := Ordinary B q.val) us
  omega

theorem retained {s : Nat}
    (miss : ∀ i : Fin n, s ≤ i.val → i.val < r →
      ¬((¬B i ∨ Qualifies c us P I i) ∧ AtPeg (run c us) (a::vs) i I))
    (big : r+2 ≤ n) :
    (∀ i, Retain B (Qualifies c us P I) s i → Visits (a::vs) i) ∧
    ∀ i : Fin n, Retain B (Qualifies c us P I) s i → i.val < r →
      ¬AtPeg (run c us) (a::vs) i I := by
  have avoid (i) (sel : Retain B (Qualifies c us P I) s i) (lo : i.val < r)
      (atI : AtPeg (run c us) (a::vs) i I) := miss i sel.1 lo ⟨sel.2,atI⟩
  refine ⟨?_,avoid⟩
  intro i hi
  by_cases lt : i.val < r
  · obtain ⟨leg,off,init,lock⟩ := cleanSuffix h.toMixed
    exact active_outside leg h.out.2.symm off lock (two_of_all big h.highSeen)
      lt (init i) (fun e => avoid i hi lt ⟨[],_,rfl,e⟩)
  · exact h.highSeen i (Nat.le_of_not_gt lt)

theorem early (t : Nat) {s : Nat} (hs : s ≤ n) (big : r+2 ≤ n)
    (miss : ∀ i : Fin n, s ≤ i.val → i.val < r →
      ¬((¬B i ∨ Qualifies c us P I i) ∧ AtPeg (run c us) (a::vs) i I))
    (ls ds : List (Move n 5)) (split : us = ls++ds)
    (all : Covers s (ds++(a::vs)))
    (pay : 2^(t+1)*count (Ordinary B s) ≤ ls.length + 2^(t+1)*(tri (t+1)+1)) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  obtain ⟨leg,off,_,lock⟩ := cleanSuffix h.toMixed
  obtain ⟨seen,safe⟩ := h.retained miss big
  have upper := upperEarly (s := s) t _ (fun _ sel => sel.1) leg seen h.out.2.symm off lock safe
  have size := retain_size hs h.elig.size h.elig.good
  have lx := h.legal
  rw [split,run_append] at upper
  rw [split] at size
  rw [split,List.append_assoc] at lx ⊢
  apply mixed_line (d := 0) _ _ _ lx hs all (count_le _) size pay
  rw [high_append]
  exact upper.mono (List.sublist_append_right ..)

theorem throughArrival (t : Nat) {q : Fin n} (low : q.val < r) (big : r+2 ≤ n)
    (miss : ∀ i : Fin n, q.val+1 ≤ i.val → i.val < r →
      ¬((¬B i ∨ Qualifies c us P I i) ∧ AtPeg (run c us) (a::vs) i I))
    (onI : run c us q = I) (qual : ¬B q ∨ Qualifies c us P I q) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  have visit : AtPeg c us q P := by
    rcases qual with ord | e
    · exact ⟨[],us,rfl,h.tower q low ord⟩
    · exact e.resolve_right (fun ne => ne onI)
  obtain ⟨ls,D,rs,eq,fromP⟩ := departure_from_visit visit
    (show run c us q ≠ P from onI ▸ h.out.1)
  have mix := h.toMixed
  rw [eq,List.append_assoc,List.cons_append] at mix
  have pay := clearDeparture t mix low fromP
  have le := work_le (A := Ordinary B q.val) ls
  refine h.early t (s := q.val+1) (by omega) big miss ls ((q,D)::rs) eq ?_ (by omega)
  obtain ⟨leg,off,start,lock⟩ := cleanSuffix mix
  rw [eq,run_append] at onI
  apply covers_to_I _ _ _ _ h.out.2.symm (before_two (two_of_all big h.highSeen) ((q,D)::rs))
    low ⟨_,List.mem_cons_self,rfl⟩ (AtPeg.front ⟨_,[],by simp,onI⟩ _)
  · exact leg
  · exact off
  · exact start
  · exact lock

theorem throughUnused (t : Nat) {q : Fin n} (low : q.val < r) (big : r+2 ≤ n)
    (miss : ∀ i : Fin n, q.val+1 ≤ i.val → i.val < r →
      ¬((¬B i ∨ Qualifies c us P I i) ∧ AtPeg (run c us) (a::vs) i I))
    (atI : AtPeg (run c us) (a::vs) q I)
    (away : run c us q ≠ I) (ap : run c us q ≠ P) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  have pay := h.clearFirst t low (h.touches _ low away ap)
  obtain ⟨leg,off,start,lock⟩ := cleanSuffix h.toMixed
  have two := two_of_all big h.highSeen
  have vq := active_outside leg h.out.2.symm off lock two low (start q) away
  exact h.early t (by omega) big miss us [] (by simp)
    (covers_to_I leg off start lock h.out.2.symm two low vq atI) pay

theorem throughSource (t : Nat) {q : Fin n} (low : q.val < r) (big : r+3 ≤ n)
    (miss : ∀ i : Fin n, q.val+1 ≤ i.val → i.val < r →
      ¬((¬B i ∨ Qualifies c us P I i) ∧ AtPeg (run c us) (a::vs) i I))
    (atI : AtPeg (run c us) (a::vs) q I) (onP : run c us q = P) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  have two := two_of_all (show r+2 ≤ n by omega) h.highSeen
  obtain ⟨leg,off,start,lock⟩ := cleanSuffix h.toMixed
  have vq := active_outside leg h.out.2.symm off lock two low (start q)
    (fun e => h.out.1 (e.symm.trans onP))
  obtain ⟨as,D,bs,eq,idle⟩ := first_disk_move _ _ vq
  have fixed : ¬Visits as q := fun ⟨m,hm,e⟩ => idle m hm e
  have fromP : run c (us++as) q = P := by
    rw [run_append,run_stationary _ _ _ idle,onP]
  have mix := h.toMixed
  rw [eq,← List.append_assoc] at mix
  have pay := clearDeparture t mix low fromP
  have pre : Visits (us++as) a.1 := by
    apply (visits_append ..).mpr
    right
    cases as with
    | nil =>
      have e : a = (q,D) := (List.cons.inj eq).1
      have bad := h.highA
      rw [e] at bad; change r ≤ q.val at bad; omega
    | cons b as => exact ⟨b,List.mem_cons_self,congrArg Prod.fst (List.cons.inj eq).1.symm⟩
  have gap := work_gap (A := Ordinary B q.val) pre
    (fun e => Nat.not_lt_of_ge h.highA (Nat.lt_trans e.1 low))
  have size := retain_size (show q.val+1 ≤ n from q.isLt) h.elig.size h.elig.good
  obtain ⟨seen,safe⟩ := h.retained miss (by omega)
  have all := h.highSeen
  rw [eq] at leg off lock atI seen safe all
  have la := ((legalPath_append ..).mp leg).1
  have offP := locked q (Nat.le_succ _) _ _ la fixed
  rw [onP] at offP
  have upper := upperLate (s := q.val+1) t _ (fun _ sel => sel.1) leg seen
    h.out.2.symm h.ne h.out.1.symm off lock safe offP
  have atI' := atI.split.resolve_left (fun old =>
    h.out.1 ((old.start_of_idle fixed).symm.trans onP))
  have none : ¬TwoHigh r as := by
    rw [word_append] at off
    rw [high_append] at lock
    have noP := locked q (Nat.le_of_lt low) _ _ la fixed
    rw [onP] at noP
    rintro ⟨j,k,gj,gk,ne,vj,vk⟩
    exact ne (only_one_high la h.out.2.symm h.ne h.out.1.symm
      (off.parts.1.sub (high_sub ..)) lock.parts.1 noP gj gk vj vk)
  have two' := two_after_single big none all
  obtain ⟨ly,ay,init,highY⟩ := cleanSuffix mix
  rw [← run_append] at atI' upper
  have covered := covers_to_I ly ay init highY h.out.2.symm two' low
    ⟨_,List.mem_cons_self,rfl⟩ atI'
  rw [eq,← List.append_assoc]
  exact mixed_line _ _ _ mix.legal q.isLt covered (count_le _) size (by omega) upper

theorem regular (t : Nat) (big : r+2 ≤ n) (extra : r+3 ≤ n ∨ Touch (run c us) a P) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  obtain ⟨s,le,miss,choice⟩ := topRank r
    (fun i => (¬B i ∨ Qualifies c us P I i) ∧ AtPeg (run c us) (a::vs) i I)
  rcases choice with rfl | ⟨q,rfl,good,seen⟩
  · have z := count_zero (A := Ordinary B 0) (fun _ hi => Nat.not_lt_zero _ hi.1)
    exact h.early t (Nat.zero_le _) big miss us [] (by simp) (fun _ bad => by omega)
      (by simp [z])
  have lo : q.val < r := le
  by_cases onI : run c us q = I
  · exact h.throughArrival t lo big miss onI good
  by_cases onP : run c us q = P
  · have clear := (((legalPath_append ..).mp h.legal).2.1).2 q
      (show q < a.1 from Nat.lt_of_lt_of_le lo h.highA)
    have huge := extra.resolve_right (fun touch =>
      touch.elim (fun e => clear.1 (onP.trans e.symm)) (fun e => clear.2 (onP.trans e.symm)))
    exact h.throughSource t lo huge miss seen onP
  · exact h.throughUnused t lo big miss seen onI onP

end Stage

end Hanoi.Replay

end ModHanoiReplayRegular

section ModHanoiReplayLast

/-! The two small high-disk cases. Cut before a move that clears
the original tower peg and keep its edge as a virtual last letter. -/
namespace Hanoi.Replay
open Essential IntervalBound

variable {n p r t : Nat} {c : Board n 5} {P Q I D : Fin 5}
  {xs ys us vs : List (Move n 5)} {a : Move n 5} {B : Fin n → Prop}

def liftMoves (xs : List (Move n p)) : List (Move (n+1) p) :=
  xs.map (fun a => (a.1.castSucc,a.2))

theorem liftPath {c : Board n p} {xs : List (Move n p)} (A : Fin p) (leg : LegalPath c xs) :
    LegalPath (withBase c A) (liftMoves xs) ∧
    run (withBase c A) (liftMoves xs) = withBase (run c xs) A ∧
    word (withBase c A) (liftMoves xs) = word c xs ∧
    (∀ r, high r (withBase c A) (liftMoves xs) = high r c xs) ∧
    ∀ i : Fin n, Visits xs i → Visits (liftMoves xs) i.castSucc := by
  induction xs generalizing c with
  | nil => exact ⟨trivial,rfl,rfl,fun _ => rfl,fun _ v => by simp [Visits] at v⟩
  | cons a xs ih =>
    obtain ⟨i,d⟩ := a
    have e : place (withBase c A) i.castSucc d = withBase (place c i d) A := by
      funext j
      induction j using Fin.lastCases with
      | last => simp [withBase,place,Fin.ne_of_gt (Fin.castSucc_lt_last i)]
      | cast j => simp [withBase,place,Fin.castSucc_inj]
    have step : Legal (withBase c A) (i.castSucc,d) := by
      refine ⟨by simpa [withBase] using leg.1.1,?_⟩
      intro j lt
      induction j using Fin.lastCases with
      | last => have := Fin.le_last i.castSucc; change Fin.last n < i.castSucc at lt; omega
      | cast j => simpa [withBase] using leg.1.2 j lt
    obtain ⟨ly,last,w,hi,v⟩ := ih leg.2
    rw [show liftMoves ((i,d)::xs) = (i.castSucc,d)::liftMoves xs from rfl]
    refine ⟨⟨step,by rwa [e]⟩,?_,?_,?_,?_⟩
    · simp only [run,e,last]
    · simp only [word,e,w]; simp [withBase]
    · intro r
      simp only [high,e,hi]; simp [withBase]
    · intro j h
      rw [visits_cons] at h ⊢
      exact h.imp (fun eq => congrArg Fin.castSucc eq) (v j)

theorem appendBase {U V : Fin p} {c : Board n p} {xs : List (Move n p)}
    (leg : LegalPath c xs) (ne : U ≠ V)
    (clear : ∀ i, run c xs i ≠ U ∧ run c xs i ≠ V) :
    LegalPath (withBase c U) (liftMoves xs ++ [(Fin.last n,V)]) ∧
    word (withBase c U) (liftMoves xs ++ [(Fin.last n,V)]) = word c xs ++ [edge U V] ∧
    ∀ r, r ≤ n → high r (withBase c U) (liftMoves xs ++ [(Fin.last n,V)]) =
      high r c xs ++ [edge U V] := by
  obtain ⟨lx,last,w,hi,_⟩ := liftPath U leg
  refine ⟨(legalPath_append ..).mpr ⟨lx,?_⟩,?_,?_⟩
  · rw [last]
    refine ⟨⟨by simpa [withBase] using ne,?_⟩,trivial⟩
    intro j lt
    induction j using Fin.lastCases with
    | last => exact False.elim ((Fin.lt_irrefl _) lt)
    | cast j => simpa [withBase] using clear j
  · rw [word_append,w,last]; simp [word,withBase]
  · intro r hr
    rw [high_append,hi,last]; simp [high,withBase,Nat.not_lt_of_le hr]

theorem appendTower (leg : LegalPath c xs) (pd : P ≠ D) (init : ∀ i, c i = P)
    (clear : ∀ i, run c xs i ≠ P ∧ run c xs i ≠ D) :
    Tower (n+1) P (word c xs ++ [edge P D]) := by
  obtain ⟨l,w,_⟩ := appendBase leg pd clear
  have eq : withBase c P = fun _ => P := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [withBase]
    | cast i => simp [withBase,init]
  rw [eq] at l w
  refine ⟨_,l,?_,by rw [w]; exact .refl _⟩
  intro i
  rw [visits_append]
  induction i using Fin.lastCases with
  | last => exact .inr ⟨_,List.mem_cons_self,rfl⟩
  | cast i =>
    left
    apply (liftPath P leg).2.2.2.2 i
    apply Classical.byContradiction
    intro fixed
    exact (clear i).1 ((run_stationary _ _ xs (fun a ha e => fixed ⟨a,ha,e⟩)).trans (init i))

theorem endpoint (leg : LegalPath c [a]) (off : Avoids Q (word c [a])) (touch : Touch c a P) :
    ∃ D, P ≠ D ∧ D ≠ Q ∧ edge (c a.1) a.2 = edge P D ∧ ∀ i, i < a.1 → c i ≠ P ∧ c i ≠ D := by
  rw [word] at off
  rcases touch with e | e
  · subst P; exact ⟨_,leg.1.1,off.step.1.2,rfl,leg.1.2⟩
  · subst P; exact ⟨_,leg.1.1.symm,off.step.1.1,edge_symm ..,fun i lt => (leg.1.2 i lt).symm⟩

theorem count_ordinary {B : Fin n → Prop} (low : ∀ i : Fin n, B i → i.val < r)
    (hr : r ≤ n) : count (Ordinary B r) + count B = r := by
  apply Eq.trans _ (count_lt hr)
  rw [← count_add (fun i (h : Ordinary B r i) (b : B i) => h.2 b)]
  apply count_congr
  intro i; by_cases b : B i <;> simp [Ordinary,b]
  exact low i b

theorem credit_cap (t b : Nat) : credit t b < 2^(t+2) := by
  have := Nat.two_pow_pos (t+2)
  unfold credit; omega

theorem startHigh (h : Stage c us a vs r B P Q I)
    (one : n = r+1) (touch : Touch (run c us) a P) (t : Nat) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  have parts := (legalPath_append ..).mp h.legal
  have off := h.off
  rw [word_append] at off
  have z := off.parts.2
  rw [word] at z
  obtain ⟨D,pd,dq,e,clear⟩ := endpoint (a := a) (c := run c us)
    ⟨parts.2.1,trivial⟩ (by rw [word]; exact Avoids.single z.step.1.1 z.step.1.2) touch
  obtain ⟨zs,u⟩ := focusRanks (Ordinary B r) parts.1
  have ordinary (i) : Ordinary B r ((ranks (Ordinary B r)).get i) :=
    (members _ _).mpr ⟨i,rfl⟩
  have tower := appendTower u.legal pd (fun i => h.tower _ (ordinary i).1 (ordinary i).2)
    (by
      rw [u.last]
      intro i
      exact clear _ (Nat.lt_of_lt_of_le (ordinary i).1 h.highA))
  have full : Tower (n-count B) P (word c (us++a::vs)) := by
    have eq := count_ordinary h.low (show r ≤ n by omega)
    have sz : n-count B = (ranks (Ordinary B r)).length + 1 := by unfold count at *; omega
    rw [sz,word_append,word,e]
    exact tower.inc (u.letters.append (.cons_cons _ (List.nil_sublist _)))
  exact (towerFourOff t full h.off).repay (credit_cap ..)

/-- A high edge touching P must occur whenever two high disks move. -/
theorem touches_later (leg : LegalPath c xs) (qi : Q ≠ I) (pq : P ≠ Q) (pi : P ≠ I)
    (offQ : Avoids Q (word c xs)) (offI : Avoids I (high r c xs)) (two : TwoHigh r xs) :
    ∃ ls b rs, xs = ls++b::rs ∧ r ≤ b.1.val ∧ Touch (run c ls) b P := by
  have bad : ¬ Avoids P (high r c xs) := by
    intro offP
    obtain ⟨i,j,gi,gj,ne,vi,vj⟩ := two
    exact ne (only_one_high leg qi pq pi (offQ.sub (high_sub ..)) offI offP gi gj vi vj)
  clear leg offQ offI two
  induction xs generalizing c with
  | nil => exact False.elim (bad (by simp [high,Avoids]))
  | cons m ms ih =>
    by_cases hit : r ≤ m.1.val ∧ Touch c m P
    · exact ⟨[],m,ms,rfl,hit⟩
    have tail : ¬ Avoids P (high r (place c m.1 m.2) ms) := by
      intro ok
      apply bad
      simp only [high]
      split
      · exact ok
      · rename_i ge
        exact (Avoids.single (fun e => hit ⟨Nat.le_of_not_gt ge,.inl e⟩)
          (fun e => hit ⟨Nat.le_of_not_gt ge,.inr e⟩)).append ok
    obtain ⟨ls,b,rs,eq,ge,u⟩ := ih tail
    exact ⟨m::ls,b,rs,by simp [eq],ge,u⟩

end Hanoi.Replay

end ModHanoiReplayLast

section ModHanoiReplayObservation

/-! Reducing a path with at most two high disks to a clearing with
an intermediate observation. -/
namespace Hanoi.Replay
open Essential

variable {n r k t : Nat} {c : Board n 5} {P Q I D : Fin 5}
  {xs ys us vs : List (Move n 5)} {a : Move n 5} {B : Fin n → Prop}

structure Observation (c : Board n 5) (xs ys : List (Move n 5)) (B : Fin n → Prop)
    (P Q I D : Fin 5) : Prop where
  ne : P ≠ Q
  out : Outside P Q I
  pd : P ≠ D
  dq : D ≠ Q
  legal : LegalPath c (xs++ys)
  off : Avoids Q (word c (xs++ys))
  tower : ∀ i, ¬B i → c i = P
  extraAway : ∀ i, B i → c i ≠ P
  middle : ∀ i, run c xs i = I ∨ run c xs i = P
  clear : ∀ i, run c (xs++ys) i ≠ P ∧ run c (xs++ys) i ≠ D
  size : count B ≤ 2
  eligible : ∀ i, B i → AtPeg c xs i P ∨ ∃ j, B j ∧ i < j ∧ AtPeg c xs j P

def ObservationPrice : Prop :=
  ∀ {n : Nat} {c : Board n 5} {xs ys : List (Move n 5)} {B : Fin n → Prop} {P Q I D : Fin 5},
    Observation c xs ys B P Q I D → ∀ t : Nat,
      Score (2^(t+1)) (word c (xs++ys) ++ [edge P D])
        (2*2^(t+1)*(n-count B+1) + 2^(t+1)*count B) (towerCharge t)

namespace Stage
variable (h : Stage c us a vs r B P Q I)
include h

theorem parked (nt : ¬Touch (run c us) a P) (i : Fin n) (lo : i.val < r) :
    run c us i = I ∨ run c us i = P := by
  apply Classical.or_iff_not_imp_left.mpr
  exact fun away => Classical.byContradiction (fun ap => nt (h.touches i lo away ap))

theorem visited (nt : ¬Touch (run c us) a P) {i : Fin n} (hi : B i)
    (qual : Qualifies c us P I i) : AtPeg c us i P := by
  rcases qual with v | off
  · exact v
  · exact ⟨us,[],by simp,(h.parked nt i (h.low i hi)).resolve_left off⟩

theorem observed (nt : ¬Touch (run c us) a P) (i : Fin n) (hi : B i) :
    AtPeg c us i P ∨ ∃ j, B j ∧ i < j ∧ AtPeg c us j P := by
  rcases h.elig.good i hi with q | ⟨j,hj,lt,q⟩
  · exact .inl (h.visited nt hi q)
  · exact .inr ⟨j,hj,lt,h.visited nt hj q⟩

/-- Project below k, omitting at least the first high letter. The next
distinguished edge is the virtual bottom move of the clearing. -/
theorem observe (proof : ObservationPrice) (t : Nat) (nt : ¬Touch (run c us) a P)
    (size : n = k+2) (le : k ≤ r) (lowB : ∀ i : Fin n, B i → i.val < k)
    (ls : List (Move n 5)) (b : Move n 5) (rs : List (Move n 5))
    (split : vs = ls++b::rs) (large : k ≤ b.1.val) (touch : Touch (run c (us++a::ls)) b P) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  let S := fun i : Fin n => i.val < k
  let F := (ranks S).get
  have short (i) : (F i).val < k := (members S _).mpr ⟨i,rfl⟩
  have len : (ranks S).length = k := count_lt (by omega)
  have sub : ∀ i, B i → S i := lowB
  have countB := count_focus sub
  have whole : us++a::vs = (us++a::ls)++b::rs := by simp [split]
  have path := h.legal
  have avoid := h.off
  rw [whole] at path avoid ⊢
  rw [word_append,word] at avoid
  have ⟨pre,tail⟩ := (legalPath_append ..).mp path
  obtain ⟨D,pd,dq,e,clear⟩ := endpoint (a := b) (c := run c (us++a::ls))
    ⟨tail.1,trivial⟩ (by rw [word]; exact Avoids.single avoid.parts.2.step.1.1 avoid.parts.2.step.1.2) touch
  have ⟨first,second⟩ := (legalPath_append ..).mp pre
  obtain ⟨as,u⟩ := focusRanks S first
  obtain ⟨bs,v⟩ := focusRanks S second
  have w := u.append v
  have obs : Observation (c ∘ F) as bs (B ∘ F) P Q I D := by
    refine ⟨h.ne,h.out,pd,dq,w.legal,avoid.parts.1.sub w.letters,?_,?_,?_,?_,?_,?_⟩
    · exact fun i no => h.tower _ (Nat.lt_of_lt_of_le (short i) le) no
    · exact fun i hi => h.extraAway (F i) hi
    · intro i
      rw [show run (c ∘ F) as = run c us ∘ F from u.last]
      exact h.parked nt _ (Nat.lt_of_lt_of_le (short i) le)
    · intro i
      rw [show run (c ∘ F) (as++bs) = run c (us++a::ls) ∘ F from w.last]
      exact clear _ (Nat.lt_of_lt_of_le (short i) large)
    · rw [show count (B ∘ F) = count B from countB]; exact h.elig.size
    · intro i hi
      rcases h.observed nt (F i) hi with p | ⟨j,bj,lt,p⟩
      · exact .inl ((u.obs i P).mp p)
      · obtain ⟨d,rfl⟩ := (members S j).mp (sub _ bj)
        refine .inr ⟨d,bj,?_,(u.obs d P).mp p⟩
        have back := order_get _ (ranks_sorted S) d i
        unfold F at lt
        by_cases eq : i = d
        · subst d; omega
        · omega
  have price := proof obs t
  rw [show count (B ∘ F) = count B from countB,
    show (ranks S).length-count B = k-count B by omega] at price
  have gap := work_gap (A := S) (xs := us++a::ls) (i := a.1)
    ((visits_append ..).mpr (.inr ⟨_,List.mem_cons_self,rfl⟩))
    (fun l => Nat.not_lt_of_ge (Nat.le_trans le h.highA) l)
  have small := count_le (B ∘ F)
  rw [show count (B ∘ F) = count B from countB,len] at small
  rw [word_append,word,e]
  apply Score.sub price (w.letters.append (.cons_cons _ (List.nil_sublist _)))
  unfold F
  simp only [List.length_append,List.length_cons,List.length_nil,length_word]
  simp only [List.length_append,List.length_cons] at gap
  have l := w.len
  rw [List.length_append] at l
  have cap : credit t (count B) ≤ 2^(t+1)*count B := Nat.min_le_left ..
  rw [show n-count B = k-count B+1+1 by omega,Nat.mul_add _ (k-count B+1) 1,Nat.mul_one]
  omega

theorem two (proof : ObservationPrice) (t : Nat) (size : n = r+2)
    (nt : ¬Touch (run c us) a P) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  obtain ⟨leg,off,_,lock⟩ := cleanSuffix h.toMixed
  have two := two_of_all (show r+2 ≤ n by omega) h.highSeen
  obtain ⟨ls,b,rs,eq,ge,touch⟩ := touches_later leg h.out.2.symm h.ne h.out.1.symm off lock two
  cases ls with
  | nil =>
    have ea : a = b := (List.cons.inj eq).1
    subst b; exact False.elim (nt touch)
  | cons d ls =>
    have eqs := List.cons.inj eq
    obtain ⟨rfl,split⟩ := eqs
    exact h.observe proof t nt size (Nat.le_refl _) h.low ls b rs split ge
      (by rw [run_append]; exact touch)

/-- If the bottom of the ordinary low tower is still on P at the
first high move, all additional disks are smaller than it. -/
theorem idle_bottom (nt : ¬Touch (run c us) a P) (d : Fin n) (ord : Ordinary B r d)
    (idle : ¬Visits us d) : ∀ i, B i → i < d := by
  have leg := ((legalPath_append ..).mp h.legal).1
  have start := h.tower d ord.1 ord.2
  have bound (j) (bj : B j) (v : AtPeg c us j P) : j < d := by
    apply Nat.lt_of_not_ge
    intro ge
    have ne : j ≠ d := fun e => ord.2 (e ▸ bj)
    obtain ⟨ls,rs,eq,atP⟩ := v
    have fix : ∀ m ∈ ls, m.1 ≠ d := by
      intro m hm e
      exact idle ⟨m,by rw [eq]; exact List.mem_append_left _ hm,e⟩
    rw [eq] at leg
    exact blocked_larger_stays_off c (show d < j by omega) ls
      ((legalPath_append ..).mp leg).1 fix (by rw [start]; exact h.extraAway _ bj)
      (atP.trans start.symm)
  intro i hi
  rcases h.observed nt i hi with u | ⟨j,hj,lt,v⟩
  · exact bound i hi u
  · have := bound j hj v; omega

theorem one_idle (proof : ObservationPrice) (t : Nat) (size : n = r+1)
    (nt : ¬Touch (run c us) a P) (d : Fin n) (ord : Ordinary B r d)
    (last : ∀ i, Ordinary B r i → i ≤ d) (idle : ¬Visits us d) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  have below := h.idle_bottom nt d ord idle
  have e : d.val+1 = r := by
    have lo := ord.1
    by_cases lt : d.val+1 < r
    · let i : Fin n := ⟨d.val+1,by omega⟩
      have ne : ¬B i := fun hi => by have := below i hi; simp [i,Fin.lt_def] at this; omega
      have bad := last i ⟨lt,ne⟩
      simp [i,Fin.le_def] at bad; omega
    · omega
  have moved := ((visits_append ..).mp (h.all d)).resolve_left idle
  have ge := h.highA
  have v := ((visits_cons ..).mp moved).resolve_left (fun eq => by omega)
  obtain ⟨ls,D,rs,eq,fix⟩ := first_disk_move d vs v
  refine h.observe proof t nt (k := d.val) (by omega) (by omega) below ls (d,D) rs eq
    (Nat.le_refl _) (.inl ?_)
  have fixed : ∀ m ∈ us++a::ls, m.1 ≠ d := by
    intro m hm ed
    rcases List.mem_append.mp hm with u | u
    · exact idle ⟨m,u,ed⟩
    · rcases List.mem_cons.mp u with rfl | m
      · omega
      · exact fix _ m ed
  exact (run_stationary c d _ fixed).trans (h.tower d ord.1 ord.2)

end Stage

end Hanoi.Replay

end ModHanoiReplayObservation

section ModHanoiReplayEarly

/-! An ordinary tower whose bottom has moved before the first high letter. -/
namespace Hanoi.Replay
open Essential GrosuCut IntervalBound
variable {n p r : Nat}

theorem liftMoves_append (xs ys : List (Move n p)) :
    liftMoves (xs++ys) = liftMoves xs ++ liftMoves ys := List.map_append

theorem clipBase {c : Board n p} {J T : Fin p} (hr : r ≤ n)
    (xs ys zs : List (Move n p)) (leg : LegalPath c (xs++ys++zs)) (jt : J ≠ T)
    (clear : ∀ i, run c (xs++ys++zs) i ≠ J ∧ run c (xs++ys++zs) i ≠ T)
    (lo : Covers r (ys++zs)) (hi : ∀ i : Fin n, r ≤ i.val → Visits zs i) :
    Saves (n+1) (word c (xs++ys++zs) ++ [edge J T])
      (xs.length + (high r (run c xs) ys).length) := by
  obtain ⟨l,w,_⟩ := appendBase leg jt clear
  rw [← w]
  rw [liftMoves_append,liftMoves_append,List.append_assoc (liftMoves xs ++ _)] at l ⊢
  have ⟨la,lz⟩ := (legalPath_append ..).mp leg
  have ⟨lx,ly⟩ := (legalPath_append ..).mp la
  have ⟨_,ex,_,_,_⟩ := liftPath J lx
  have ey := (liftPath J ly).2.2.2.1 r
  rw [← ey,← ex,show xs.length = (liftMoves xs).length by simp [liftMoves]]
  apply clip (by omega)
  · exact l
  · intro i lt
    induction i using Fin.lastCases with
    | last => simp at lt; omega
    | cast i =>
      rw [← List.append_assoc,← liftMoves_append,visits_append]
      apply Or.inl
      rw [List.append_assoc] at leg
      exact (liftPath J ((legalPath_append ..).mp leg).2).2.2.2.2 i (lo i lt)
  · intro i ge
    rw [visits_append]
    induction i using Fin.lastCases with
    | last => exact .inr ⟨_,List.mem_cons_self,rfl⟩
    | cast i => exact .inl ((liftPath J lz).2.2.2.2 i (hi i ge))

theorem simple_price (t r a : Nat)
    (lo : 2^(t+1)*r ≤ a + 2^(t+1)*(tri (t+1)+1)) :
    2^(t+1)*(r+1) ≤ a + towerCharge t := by
  have h := clip_price t 0 r a 0 lo (by decide)
  simp only [Nat.add_zero,Nat.mul_add,Nat.mul_one] at h ⊢
  omega

theorem early_save (t : Nat) (P I J T : Fin 4) (pi : P ≠ I) (jt : J ≠ T)
    (m : Fin n) (hm : m.val+1=n) (xs : List (Move n 4))
    (leg : LegalPath (fun _ => P) xs) (vm : Visits xs m)
    (park : ∀ i, run (fun _ => P) xs i = I ∨ run (fun _ => P) xs i = P)
    (clear : ∀ i, run (fun _ => P) xs i ≠ J ∧ run (fun _ => P) xs i ≠ T) :
    ∃ d, Saves (n+1) (word (fun _ => P) xs ++ [edge J T]) d ∧
      2^(t+1)*(n+1) ≤ d + towerCharge t := by
  let c : Board n 4 := fun _ => P
  obtain ⟨us,D,vs,rfl,fix⟩ := first_disk_move m xs vm
  let ys := (m,D)::vs
  obtain ⟨lu,ly⟩ := (legalPath_append c us ys).mp leg
  have stay : run c us m = P := run_stationary c m us fix
  have pd : P ≠ D := stay ▸ ly.1.1
  have cm (i) (lt : i < m) : run c us i ≠ P ∧ run c us i ≠ D := by
    rw [← stay]; exact ly.1.2 i lt
  have ends (i) : run c (us++ys) i = I ∨ run c (us++ys) i = P := park i
  have moved : Visits ys m := ⟨_,List.mem_cons_self,rfl⟩
  have act (i) (endP : run c (us++ys) i = P ∨ run c (us++ys) i = D) : Visits ys i := by
    by_cases e : i = m
    · exact e.symm ▸ moved
    apply Classical.byContradiction
    intro fixed
    rw [run_append,run_stationary _ i ys (fun a ha eq => fixed ⟨a,ha,eq⟩)] at endP
    exact (endP.elim (cm i (by omega)).1 (cm i (by omega)).2)
  by_cases di : D = I
  · have pay := lowClear t P m us D (by
      rw [List.append_cons] at leg
      exact ((legalPath_append ..).mp leg).1)
    rw [hm] at pay
    have all (i) : Visits ys i := act i (by rw [di]; exact (ends i).symm)
    have save := clipBase (Nat.le_refl n) us [] ys (c := c)
      (by simpa using leg) jt (by simpa using clear)
      (by intro i _; exact all i) (fun i _ => all i)
    rw [List.append_nil] at save
    exact ⟨_,save,by have := simple_price t n _ pay; omega⟩
  obtain ⟨r,hr,off,hit⟩ := topRank m.val (fun i => AtPeg c (us++ys) i I)
  obtain ⟨as,bs,eq,start,empty,covered⟩ := lowStart t P I pi m us ys r hr leg
    (fun i lt => (cm i lt).1) hit
  have highPay := highClear m r hr P I D pi pd di us lu cm
    (fun i ge lt v => off i ge lt (v.front ys))
  change 2^(m.val-r)-1 ≤ (high r c us).length at highPay
  rw [eq,high_append,show high r c as = [] from empty,List.nil_append] at highPay
  have pay := clip_price t _ _ _ _ start highPay
  rw [show r+(m.val-r)+2 = n+1 by omega] at pay
  have activeHi (i : Fin n) (ge : r ≤ i.val) : Visits ys i := by
    by_cases e : i = m
    · exact e.symm ▸ moved
    exact act i (.inl ((ends i).resolve_left (fun atI => off i ge (by omega) ⟨_,[],by simp,atI⟩)))
  have actLo : Covers r (bs ++ ys) := by
    intro i hi
    rcases covered i hi with vi | ⟨d,lt,vd,seen⟩
    · exact vi
    rcases ends i with atI | atP
    · have l : LegalPath c (us++ys) := leg
      rw [eq,List.append_assoc] at l atI
      rw [run_append] at atI
      exact seen.activation ((legalPath_append ..).mp l).2 lt vd atI
    · exact (visits_append ..).mpr (.inr (act _ (.inl atP)))
  change LegalPath c (us++ys) at leg
  change ∀ i, run c (us++ys) i ≠ J ∧ run c (us++ys) i ≠ T at clear
  change ∃ d, Saves _ (word c (us++ys) ++ _) d ∧ _
  rw [eq] at leg clear ⊢
  exact ⟨_,clipBase (by omega) as bs ys leg jt clear actLo activeHi,pay⟩

variable {c : Board n 5} {P Q I J T : Fin 5} {B : Fin n → Prop}
  {xs us vs : List (Move n 5)} {a : Move n 5}

theorem early_strong (t : Nat) (m : Fin n) (hm : m.val+1=n) (leg : LegalPath c xs)
    (vm : Visits xs m) (off : Avoids Q (word c xs)) (pq : P ≠ Q) (out : Outside P Q I)
    (init : ∀ i, c i = P) (park : ∀ i, run c xs i = I ∨ run c xs i = P)
    (jt : J ≠ T) (jq : J ≠ Q) (tq : T ≠ Q)
    (clear : ∀ i, run c xs i ≠ J ∧ run c xs i ≠ T) :
    Strong t (n+1) (word c xs ++ [edge J T]) := by
  obtain ⟨ys,ly,last,w,mov⟩ := shrink c xs leg off (fun i => by rw [init]; exact pq)
  have start : omitPeg Q ∘ c = fun _ => omitPeg Q P := by funext i; simp [init]
  have avoid (i) : run c xs i ≠ Q := (park i).elim
    (fun e => e.symm ▸ out.2) (fun e => e.symm ▸ pq)
  rw [start] at ly last w
  obtain ⟨d,⟨V,play,sub,len⟩,pay⟩ :=
    early_save t (omitPeg Q P) (omitPeg Q I) (omitPeg Q J) (omitPeg Q T)
      (fun eq => out.1.symm (omit_inj pq out.2 eq)) (fun eq => jt (omit_inj jq tq eq))
      m hm ys ly (mov _ vm)
      (by rw [last]; intro i; exact (park i).imp (congrArg _) (congrArg _))
      (by rw [last]; intro i; exact ⟨fun eq => (clear i).1 (omit_inj (avoid i) jq eq),
        fun eq => (clear i).2 (omit_inj (avoid i) tq eq)⟩)
  have sc : Score (2^(t+1)) (word (fun _ => omitPeg Q P) ys ++ [edge (omitPeg Q J) (omitPeg Q T)])
      (2*2^(t+1)*(n+1)) (towerCharge t) :=
    ⟨_,V,play,sub,by rw [Nat.mul_assoc]; omega⟩
  have h := sc.map (liftPeg Q) (fun _ _ => lift_inj Q)
  rw [List.map_append,w,List.map_cons,List.map_nil,rename_edge,lift_omit _ _ jq,lift_omit _ _ tq] at h
  exact h

theorem Stage.earlyBottom (h : Stage c us a vs r B P Q I)
    (t : Nat) (size : n = r+1) (nt : ¬Touch (run c us) a P)
    (d : Fin n) (ord : Ordinary B r d)
    (last : ∀ i, Ordinary B r i → i ≤ d) (mv : Visits us d) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  have parts := (legalPath_append ..).mp h.legal
  have off := h.off
  rw [word_append,word] at off
  obtain ⟨zs,u⟩ := focusRanks (Ordinary B r) parts.1
  have ordinary (i) : Ordinary B r ((ranks (Ordinary B r)).get i) :=
    (members _ _).mpr ⟨i,rfl⟩
  obtain ⟨j,ej⟩ := (members _ _).mp ord
  have top : j.val+1 = (ranks (Ordinary B r)).length := by
    by_cases e : j.val+1 < (ranks (Ordinary B r)).length
    · let k : Fin (ranks (Ordinary B r)).length := ⟨j.val+1,e⟩
      have gt := order_get _ (ranks_sorted _) j k (Nat.lt_succ_self _)
      rw [ej] at gt
      have := last _ (ordinary k); omega
    · omega
  have eq := count_ordinary h.low (show r ≤ n by omega)
  have sz : n-count B = (ranks (Ordinary B r)).length + 1 := by unfold count at *; omega
  have full := early_strong t j top u.legal (u.hit _ (by rwa [ej])) (off.parts.1.sub u.letters)
    h.ne h.out (fun i => h.tower _ (ordinary i).1 (ordinary i).2)
    (by rw [u.last]; exact fun i => h.parked nt _ (ordinary i).1)
    parts.2.1.1 off.parts.2.step.1.1 off.parts.2.step.1.2
    (by rw [u.last]; exact fun i => parts.2.1.2 _ (Nat.lt_of_lt_of_le (ordinary i).1 h.highA))
  rw [sz,word_append,word]
  exact (full.repay (credit_cap ..)).mono (u.letters.append (.cons_cons _ (List.nil_sublist _)))


theorem ObservationPrice.mixed (proof : ObservationPrice) : MixedPrice := by
  intro n r c ys B P Q I h t
  obtain ⟨us,a,vs,eq,ge,prior,elig⟩ := h.event
  subst ys
  have s : Stage c us a vs r B P Q I := ⟨h,ge,prior,elig⟩
  by_cases big : r+3 ≤ n
  · exact s.regular t (by omega) (.inl big)
  by_cases touch : Touch (run c us) a P
  · by_cases two : r+2 ≤ n
    · exact s.regular t two (.inr touch)
    · exact startHigh s (by omega) touch t
  by_cases two : n = r+2
  · exact s.two proof t two touch
  have size : n = r+1 := by omega
  obtain ⟨k,_,none,hit⟩ := topRank r (Ordinary B r)
  rcases hit with rfl | ⟨d,rfl,ord⟩
  · have e : count (Ordinary B r) = 0 := by
      rw [← count_none n]
      exact count_congr (fun i => iff_false_intro (fun hi => none i (Nat.zero_le _) hi.1 hi))
    have eq := count_ordinary h.low (show r ≤ n by omega)
    rw [show n-count B = 1 by omega]
    apply Strong.repay _ (credit_cap ..)
    apply Score.empty
    have tr : 1 ≤ tri (t+2) := by
      exact Nat.le_trans (show 1 ≤ tri 2 by decide) (FrameLevels.tri_mono (by omega))
    have pay := Nat.mul_le_mul_left (2^(t+1)) tr
    rw [towerCharge,Nat.mul_add,Nat.mul_one,Nat.mul_one]
    omega
  · have last : ∀ i, Ordinary B r i → i ≤ d := by
      intro i hi
      exact Nat.le_of_not_gt (fun gt => none i gt hi.1 hi)
    by_cases mv : Visits us d
    · exact s.earlyBottom t size touch d ord last mv
    · exact s.one_idle proof t size touch d ord last mv

end Hanoi.Replay

end ModHanoiReplayEarly

section ModHanoiReplaySavings

/-! Savings from two groups at a clearing. The lower group is retained
from a departure, while the upper group may be reranked. -/
namespace Hanoi.Replay
open Essential GrosuCut IntervalBound

variable {n p r j a b t k g : Nat} {P D : Fin p} {c : Board n p}
  {xs ys zs : List (Move n p)} {V : Word p}

theorem Savings.insert (hr : r ≤ n) (leg : LegalPath c (xs++ys))
    (pd : P ≠ D) (clear : ∀ i, run c (xs++ys) i ≠ P ∧ run c (xs++ys) i ≠ D)
    (lo : Covers r ys)
    (save : Saves j (high r (run c xs) ys ++ [edge P D]) b) :
    Saves (r+j) (word c (xs++ys) ++ [edge P D]) (xs.length+b) := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  rw [run_append] at clear
  obtain ⟨l,w,h⟩ := appendBase ((legalPath_append ..).mp leg).2 pd clear
  have all : Covers r (liftMoves ys ++ [(Fin.last (r+m),D)]) := by
    intro i hi
    induction i using Fin.lastCases with
    | last => simp at hi; omega
    | cast i => exact (visits_append ..).mpr (.inl
        ((liftPath P ((legalPath_append ..).mp leg).2).2.2.2.2 i (lo i hi)))
  obtain ⟨W,play,sub,len⟩ := save
  rw [← h r hr] at sub len
  obtain ⟨U,u,inc,eq⟩ := reinsert (m := m+1) r _ _ l all sub play
  rw [word_append,List.append_assoc]
  rw [w] at inc
  refine ⟨U,u,inc.trans (List.sublist_append_right ..),?_⟩
  simp only [liftMoves,List.length_map,List.length_append,List.length_cons,List.length_nil,
    length_word] at len eq ⊢
  omega

theorem Savings.price (hb : b ≤ n) (save : Saves j V a)
    (enough : n+1 ≤ j+g) (paid : 2^(t+1)*(n-b+1+g) ≤ a + towerCharge t) :
    Score (2^(t+1)) V (2*2^(t+1)*(n-b+1)+2^(t+1)*b) (towerCharge t) := by
  obtain ⟨W,play,sub,len⟩ := save
  refine ⟨j,W,play,sub,?_⟩
  have h := Nat.mul_le_mul_left (2^(t+1)) (show n-b+1+b ≤ j+g by omega)
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at h paid ⊢
  omega

theorem work_disjoint {A C : Fin n → Prop} (apart : ∀ i, A i → C i → False)
    (xs : List (Move n p)) : work A xs + work C xs ≤ xs.length := by
  have u := work_mono (C := fun i => ¬ A i) (fun i h a => apart i a h) xs
  have e := work_split (A := A) (B := fun i => ¬ A i) (xs := xs)
    (fun _ h no => no h) (fun i _ => Classical.em (A i))
  omega

theorem work_high {A : Fin n → Prop} (ge : ∀ i : Fin n, A i → r ≤ i.val)
    (c : Board n p) (xs : List (Move n p)) : work A xs ≤ (high r c xs).length := by
  rw [high_length]
  apply Nat.le_trans (work_mono (C := fun i => r ≤ i.val) ge xs)
  apply Nat.le_of_eq
  unfold work
  congr 1
  funext a
  exact decide_eq_decide.mpr Iff.rfl

theorem gap_high {A : Fin n → Prop} (ge : ∀ i : Fin n, A i → r ≤ i.val)
    (c : Board n p) {i : Fin n} (mv : Visits xs i) (gi : r ≤ i.val) (no : ¬ A i) :
    work A xs + 1 ≤ (high r c xs).length := by
  obtain ⟨m,hm,e⟩ := mv
  obtain ⟨ls,rs,rfl⟩ := List.append_of_mem hm
  have ha := work_high ge c ls
  have hb := work_high ge (place (run c ls) m.1 m.2) rs
  rw [work_append,high_append,List.length_append,high,ite_eq_right (by omega),List.length_cons]
  have skip : work A (m::rs) = work A rs := by simp [work,e,no]
  omega

theorem Savings.combine {A : Fin n → Prop} (hr : r ≤ n) (hb : b ≤ n)
    (leg : LegalPath c (xs++ys++zs))
    (pd : P ≠ D) (clear : ∀ i, run c (xs++ys++zs) i ≠ P ∧ run c (xs++ys++zs) i ≠ D)
    (lo : Covers r (ys++zs)) (ge : ∀ i : Fin n, A i → r ≤ i.val)
    (low : 2^(t+1)*a ≤ work (fun i => i.val < r) xs + 2^(t+1)*(tri (t+1)+1))
    (transfer : 2^(count A)-1 ≤ work A (xs++ys))
    (save : Saves j (high r (run c xs) ys ++
      (high r (run c (xs++ys)) zs ++ [edge P D])) (work A ys))
    (enough : n+1 ≤ r+j+g) (cnt : n-b+1+g ≤ a+count A+2) :
    Score (2^(t+1)) (word c (xs++ys++zs) ++ [edge P D])
      (2*2^(t+1)*(n-b+1)+2^(t+1)*b) (towerCharge t) := by
  rw [List.append_assoc] at leg clear ⊢
  rw [run_append,← List.append_assoc,← high_append] at save
  refine Savings.price hb (Savings.insert hr leg pd clear lo save) enough ?_
  have h := clip_price t _ _ _ _ low transfer
  have w := work_disjoint (A := fun i : Fin n => i.val < r) (C := A)
    (fun i lt hi => Nat.not_lt_of_ge (ge i hi) lt) xs
  rw [work_append] at h
  exact Nat.le_trans (Nat.mul_le_mul_left _ cnt) (by omega)

theorem upperPlay {A : Fin n → Prop} (leg : LegalPath c xs)
    (pd : P ≠ D) (clear : ∀ i, run c xs i ≠ P ∧ run c xs i ≠ D)
    (ge : ∀ i : Fin n, A i → r ≤ i.val) (all : ∀ i, A i → Visits xs i) :
    ∃ W, Plays (count A+1) W ∧ W.Sublist (high r c xs ++ [edge P D]) := by
  change ∃ W, Plays ((ranks A).length+1) W ∧ W.Sublist (high r c xs ++ [edge P D])
  obtain ⟨ys,h⟩ := focusRanks A leg
  have mem (j) : A ((ranks A).get j) := (members A _).mpr ⟨j,rfl⟩
  have sub := h.upper r 0 (fun j _ => ge _ (mem j))
  rw [high_zero] at sub
  obtain ⟨l,w,_⟩ := appendBase h.legal pd (by rw [h.last]; exact fun j => clear _)
  refine ⟨_,⟨_,_,l,?_,w⟩,sub.append (.refl _)⟩
  intro i
  rw [visits_append]
  induction i using Fin.lastCases with
  | last => exact .inr ⟨_,List.mem_cons_self,rfl⟩
  | cast j => exact .inl ((liftPath P h.legal).2.2.2.2 j (h.hit _ (all _ (mem j))))

theorem upperSave {A S : Fin n → Prop} (leg : LegalPath c (ys++zs))
    (pd : P ≠ D) (clear : ∀ i, run c (ys++zs) i ≠ P ∧ run c (ys++zs) i ≠ D)
    (ge : ∀ i : Fin n, A i → r ≤ i.val) (gs : ∀ i : Fin n, S i → r ≤ i.val)
    (all : ∀ i, S i → Visits zs i) :
    Saves (count S+1) (high r c ys ++
      (high r (run c ys) zs ++ [edge P D])) (work A ys) := by
  rw [run_append] at clear
  obtain ⟨W,play,sub⟩ := upperPlay ((legalPath_append ..).mp leg).2 pd clear gs all
  refine ⟨W,play,sub.trans (List.sublist_append_right ..),?_⟩
  rw [List.length_append]
  have := work_high ge c ys
  have := sub.length_le
  omega


theorem stackIdle {L : Fin p} (leg : LegalPath c xs) (off : Avoids L (word c xs)) :
    ∃ ys, LegalPath (stack (fun _ : Fin 1 => L) c) ys ∧
      word (stack (fun _ : Fin 1 => L) c) ys = word c xs ∧
      ∀ i, Visits xs i → Visits ys (Fin.natAdd 1 i) := by
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    obtain ⟨i,b⟩ := a
    rw [word] at off
    obtain ⟨ys,ly,w,h⟩ := ih leg.2 off.step.2
    refine ⟨(Fin.natAdd 1 i,b)::ys,?_,?_,?_⟩
    · simp only [LegalPath,legal_right,place_right]
      exact ⟨⟨leg.1,fun _ => ⟨off.step.1.1.symm,off.step.1.2.symm⟩⟩,ly⟩
    · simp only [word,stack_right,place_right,w]
    · intro j v
      rw [visits_cons] at v ⊢
      exact v.imp (congrArg (Fin.natAdd 1)) (h j)

theorem Plays.park {U L : Fin p} (play : Plays n V) (ne : U ≠ L)
    (off : Avoids L V) : Plays (1+n) (edge U L::V) := by
  obtain ⟨c,xs,leg,all,rfl⟩ := play
  obtain ⟨ys,ly,w,h⟩ := stackIdle leg off
  let z : Fin 1 := 0
  let f : Board 1 p := fun _ => U
  have eq : place f z L = fun _ => L := by
    funext i
    have : i = z := by omega
    simp [place,this]
  refine ⟨stack f c,(z.castAdd n,L)::ys,?_,?_,?_⟩
  · simp only [LegalPath,legal_left,place_left,eq]
    exact ⟨⟨ne,fun i hi => by change i < z at hi; omega⟩,ly⟩
  · intro i
    rw [visits_cons]
    induction i using Fin.addCases with
    | left i => exact .inl (congrArg (fun j : Fin 1 => j.castAdd n) (show z = i by omega))
    | right i => exact .inr (h i (all _))
  · simp only [word,stack_left,place_left,eq,w]; rfl

theorem arrivalLetter {i : Fin n} {L : Fin p} (ge : r ≤ i.val)
    (init : c i ≠ L) (atL : run c xs i = L) :
    ∃ U, U ≠ L ∧ edge U L ∈ high r c xs := by
  induction xs generalizing c with
  | nil => exact False.elim (init atL)
  | cons a xs ih =>
    by_cases hit : place c a.1 a.2 i = L
    · have eq : i = a.1 := by
        by_cases e : i = a.1
        · exact e
        · simp [place,e] at hit; contradiction
      subst i
      simp [place] at hit
      exact ⟨_,init,by rw [high,ite_eq_right (Nat.not_lt_of_ge ge),hit]; exact List.mem_cons_self⟩
    · obtain ⟨U,ne,m⟩ := ih hit atL
      exact ⟨U,ne,by rw [high]; split; exact m; exact List.mem_cons_of_mem _ m⟩


theorem avoids_band {L : Fin p} {s : Nat} (h : Avoids L (high s c xs))
    (lo : ∀ i : Fin n, r ≤ i.val → i.val < s → Visits xs i → ¬AtPeg c xs i L) :
    Avoids L (high r c xs) := by
  induction xs generalizing c with
  | nil => simp [high,Avoids]
  | cons a xs ih =>
    have miss (i : Fin n) (ge : r ≤ i.val) (lt : i.val < s) (v : Visits xs i) :
        ¬AtPeg (place c a.1 a.2) xs i L :=
      fun w => lo i ge lt ((visits_cons ..).mpr (.inr v)) (atPeg_cons.mpr (.inr w))
    have tail : Avoids L (high s (place c a.1 a.2) xs) := by
      rw [high] at h; split at h; exact h; exact h.step.2
    have good := ih tail miss
    rw [high]; split
    · exact good
    · rename_i ge
      by_cases lt : a.1.val < s
      · have no := lo _ (Nat.le_of_not_gt ge) lt ⟨_,List.mem_cons_self,rfl⟩
        have u : c a.1 ≠ L := fun e => no (atPeg_cons.mpr (.inl e))
        have v : a.2 ≠ L := fun e => no (atPeg_cons.mpr
          (.inr ⟨[],xs,rfl,by simp [place,run,e]⟩))
        exact (Avoids.single u v).append good
      · rw [high,ite_eq_right lt] at h
        exact (Avoids.single h.step.1.1 h.step.1.2).append good

theorem parkedSave {A S : Fin n → Prop} {e : Fin n} {L U : Fin p}
    (leg : LegalPath c (ys++zs))
    (pd : P ≠ D) (clear : ∀ i, run c (ys++zs) i ≠ P ∧ run c (ys++zs) i ≠ D)
    (ge : ∀ i : Fin n, A i → r ≤ i.val) (gs : ∀ i : Fin n, S i → r ≤ i.val)
    (all : ∀ i, S i → Visits zs i)
    (arrive : edge U L ∈ high r c ys) (ne : U ≠ L)
    (mv : Visits ys e) (big : r ≤ e.val) (no : ¬A e)
    (off : Avoids L (high r (run c ys) zs ++ [edge P D])) :
    Saves (1+(count S+1)) (high r c ys ++
      (high r (run c ys) zs ++ [edge P D])) (work A ys) := by
  rw [run_append] at clear
  obtain ⟨W,play,sub⟩ := upperPlay ((legalPath_append ..).mp leg).2 pd clear gs all
  refine ⟨edge U L::W,play.park ne (off.sub sub),?_,?_⟩
  · exact (List.singleton_sublist.mpr arrive).append sub
  · rw [List.length_cons,List.length_append]
    have := gap_high ge c mv big no
    have := sub.length_le
    omega

end Hanoi.Replay

end ModHanoiReplaySavings

section ModHanoiReplayTransfer

/-! Three usable pegs for the upper transfer and four for clearing
the ordinary disks of the lower group. -/
namespace Hanoi.Replay
open Essential IntervalBound GrosuCut

variable {n r t : Nat} {P Q I D U L R : Fin 5}
  {c : Board n 5} {xs ys zs : List (Move n 5)} {B A : Fin n → Prop}

theorem transferPrice (leg : LegalPath c xs) (off : Avoids Q (word c xs))
    (pq : P ≠ Q) (pl : P ≠ L) (lq : L ≠ Q) (pu : P ≠ U) (lu : L ≠ U) (uq : U ≠ Q)
    (init : ∀ i, A i → c i = P)
    (miss : ∀ i, A i → ¬ AtPeg c xs i L)
    (clear : ∀ i, A i → run c xs i ≠ P ∧ run c xs i ≠ U) :
    2^(count A)-1 ≤ work A xs := by
  by_cases ex : ∃ i, A i
  case neg =>
    rw [count_zero (fun i h => ex ⟨i,h⟩)]
    exact Nat.zero_le _
  obtain ⟨d,hd⟩ := ex
  let T := run c xs d
  have tp : T ≠ P := (clear d hd).1
  have avoid (i) (hi : A i) : ¬ AtPeg c xs i Q :=
    off.stays (by rw [init _ hi]; exact pq)
  have atEnd (i) (hi : A i) : run c xs i ≠ L ∧ run c xs i ≠ Q :=
    ⟨fun e => miss i hi ⟨_,[],by simp,e⟩,fun e => avoid i hi ⟨_,[],by simp,e⟩⟩
  have ⟨tl,tq⟩ := atEnd _ hd
  have tu : T ≠ U := (clear _ hd).2
  have finish (i) (hi : A i) : run c xs i = T := by
    have ⟨il,iq⟩ := atEnd i hi
    have ⟨ip,iu⟩ := clear i hi
    exact (fiveCover tp tq tl tu pq pl pu lq.symm uq.symm lu ip iq iu).resolve_right il
  obtain ⟨ys,h⟩ := focusRanks A leg
  let f := (ranks A).get
  have mem i : A (f i) := (members _ _).mpr ⟨i,rfl⟩
  let σ : Fin 5 → Fin 3 := omitPeg (omitPeg Q L) ∘ omitPeg Q
  have inj (x y : Fin 5) (hx : x ≠ L ∧ x ≠ Q) (hy : y ≠ L ∧ y ≠ Q) (e : σ x = σ y) : x = y :=
    omit_inj hx.2 hy.2 (omit_inj (fun eq => hx.1 (omit_inj hx.2 lq eq))
      (fun eq => hy.1 (omit_inj hy.2 lq eq)) e)
  have valid : Throughout (fun b => ∀ i, b (id i) ≠ L ∧ b (id i) ≠ Q) (c ∘ f) ys := by
    apply throughout_of_prefixes
    intro us vs eq i
    exact ⟨fun e => miss _ (mem i) ((h.obs i L).mpr ⟨_,_,eq,e⟩),
      fun e => avoid _ (mem i) ((h.obs i Q).mpr ⟨_,_,eq,e⟩)⟩
  obtain ⟨zs,lz,last,len,_⟩ := replay id (fun _ _ lt => lt)
    (fun x => x ≠ L ∧ x ≠ Q) σ inj (c ∘ f) ys h.legal valid
  have start : σ ∘ (c ∘ f) ∘ id = fun _ => σ P := by
    funext i; exact congrArg σ (init _ (mem i))
  have endAt : σ ∘ run (c ∘ f) ys ∘ id = fun _ => σ T := by
    rw [show run (c ∘ f) ys = run c xs ∘ f from h.last]
    funext i; exact congrArg σ (finish _ (mem i))
  rw [start] at lz last
  rw [endAt] at last
  have h3 := three_tower _ _ _ (fun e => tp (inj T P ⟨tl,tq⟩ ⟨pl,pq⟩ e.symm)) zs lz last
  rw [h.len] at len
  exact Nat.le_trans h3 len

theorem beforeDeparture (t : Nat) {d : Fin n}
    (leg : LegalPath c (xs++(d,U)::ys)) (off : Avoids Q (word c (xs++(d,U)::ys)))
    (pq : P ≠ Q) (init : ∀ i, ¬B i → c i = P) (fromP : run c xs d = P) :
    2^(t+1)*count (Ordinary B (d.val+1)) ≤
      work (fun i => i.val < d.val+1) xs + 2^(t+1)*(tri (t+1)+1) := by
  have parts := (legalPath_append ..).mp leg
  have step : Legal (run c xs) (d,U) := parts.2.1
  simp only [Legal,fromP] at step
  rw [word_append,word] at off
  apply Nat.le_trans (Nat.mul_le_mul_left _ (ordinary_step B d))
  have lo := clearPrice t parts.1 off.parts.1 (Ordinary B d.val) pq off.parts.2.step.1.2 step.1
    (fun j hj => init j hj.2) (fun j hj => step.2 j hj.1)
  exact Nat.le_trans lo (Nat.add_le_add_right (work_mono
    (fun i (hi : Ordinary B d.val i) => Nat.lt_succ_of_lt hi.1) _) _)

def Clearing (t : Nat) (B : Fin n → Prop) (P D : Fin 5) (c : Board n 5)
    (xs : List (Move n 5)) : Prop :=
  Score (2^(t+1)) (word c xs ++ [edge P D])
    (2*2^(t+1)*(n-count B+1) + 2^(t+1)*count B) (towerCharge t)

namespace Observation
variable (h : Observation c xs ys B P Q I D)
include h

theorem away (i : Fin n) : c i ≠ Q := by
  by_cases v : Visits xs i
  · exact h.off.start ((visits_append ..).mpr (.inl v))
  have e := run_stationary c i xs (fun m hm eq => v ⟨m,hm,eq⟩)
  have u := h.middle i
  rw [e] at u
  exact u.elim (fun s => s.symm ▸ h.out.2) (fun s => s.symm ▸ h.ne)

theorem largestVisit {m : Fin n} (hm : m.val+1 = n) : AtPeg c xs m P := by
  by_cases b : B m
  · exact (h.eligible m b).resolve_right (by rintro ⟨j,_,gt,_⟩; omega)
  · exact ⟨[],xs,rfl,h.tower m b⟩

theorem firstGroup (t : Nat) {m : Fin n} (hm : m.val+1=n) (onI : run c xs m = I) :
    Clearing t B P D c (xs++ys) := by
  obtain ⟨as,U,bs,eq,fromP⟩ := departure_from_visit (h.largestVisit hm)
    (fun e => h.out.1 (onI.symm.trans e))
  have leg := h.legal
  have off := h.off
  have clear := h.clear
  have mid := h.middle
  rw [eq,List.append_assoc] at leg off clear ⊢
  rw [eq,run_append] at onI mid
  let ws := (m,U)::bs
  have part : LegalPath (run c as) ws :=
    ((legalPath_append ..).mp (((legalPath_append ..).mp leg).2)).1
  have all (i : Fin n) : Visits ws i := by
    have mv : Visits ws m := ⟨_,List.mem_cons_self,rfl⟩
    by_cases e : i = m
    · exact e.symm ▸ mv
    have lt : i < m := by omega
    rcases mid i with atI | atP
    · exact (AtPeg.final (run c as) ws m).activation part lt mv (atI.trans onI.symm)
    · apply Classical.byContradiction
      intro no
      have bad := part.1.2 i lt
      exact bad.1 ((run_stationary _ _ _ (fun a ha he => no ⟨a,ha,he⟩)).symm.trans
        (atP.trans fromP.symm))
  have lo := beforeDeparture t (B := B) leg off h.ne h.tower fromP
  rw [hm] at lo
  have cnt : count (Ordinary B n) = n-count B := by
    have e := count_ordinary (B := B) (r := n) (fun i _ => i.isLt) (Nat.le_refl _)
    omega
  rw [cnt] at lo
  have pay := simple_price t _ as.length (Nat.le_trans lo (Nat.add_le_add_right (work_le _) _))
  have save := clipBase (Nat.le_refl n) as [] (ws++ys) (c := c)
    (by rw [List.append_nil]; exact leg) h.pd (by rw [List.append_nil]; exact clear)
    (fun i _ => (visits_append ws ys i).mpr (.inl (all i))) (fun i ge => by omega)
  rw [List.append_nil] at save
  exact Savings.price (g := 0) (count_le B) save (by omega) (by simpa [high] using pay)

end Observation

end Hanoi.Replay

end ModHanoiReplayTransfer
