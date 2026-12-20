import Conjectures.ArxivProblems.FrameStewart.Propagation
import Conjectures.ArxivProblems.FrameStewart.ReplayFlow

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

section ModHanoiReplayWindow

/-! Choosing the lower group and its starting time in a clearing.
The upper group starts after the intermediate observation. -/
namespace Hanoi.Replay
open Essential IntervalBound GrosuCut

variable {n r : Nat} {P Q I D U L R : Fin 5} {m : Fin n}
  {c : Board n 5} {xs ys zs as bs : List (Move n 5)} {B : Fin n → Prop}

structure Window (c : Board n 5) (xs ys zs : List (Move n 5)) (B : Fin n → Prop)
    (P Q I D U R L : Fin 5) (m : Fin n) : Prop extends Observation c xs (ys++zs) B P Q I D where
  top : m.val+1 = n
  pl : P ≠ L
  lq : L ≠ Q
  ld : L ≠ D
  pu : P ≠ U
  lu : L ≠ U
  uq : U ≠ Q
  before : ∀ i, i < m → run c (xs++ys) i ≠ P ∧ run c (xs++ys) i ≠ U
  ends : ∀ i, run c (xs++ys++zs) i = R ∨ run c (xs++ys++zs) i = L
  move : Visits zs m
  reach : AtPeg (run c (xs++ys)) zs m R

theorem Observation.window (h : Observation c xs ys B P Q I D)
    (hm : m.val+1=n) (onP : run c xs m = P) :
    ∃ us vs U R L, ys = us++vs ∧ Window c xs us vs B P Q I D U R L m := by
  have away : run c (xs++ys) m ≠ Q := off_after h.off m (h.away m)
  have endP := (h.clear m).1
  rw [run_append] at endP
  obtain ⟨us,U,vs,eq,_,fromP⟩ := departure onP endP
  subst ys
  let ws := (m,U)::vs
  have orig : run c (xs++us) m = P := by rw [run_append]; exact fromP
  have leg := h.legal
  have off := h.off
  rw [← List.append_assoc] at leg off
  have step : Legal (run c (xs++us)) (m,U) := ((legalPath_append ..).mp leg).2.1
  simp only [Legal,orig] at step
  rw [word_append,word] at off
  have uq : U ≠ Q := off.parts.2.step.1.2
  have target : ∃ R, R ≠ P ∧ R ≠ Q ∧ R ≠ D ∧ (R = U ∨ U = D) ∧
      AtPeg (run c (xs++us)) ws m R := by
    by_cases ud : U = D
    · refine ⟨_,(h.clear m).1,away,(h.clear m).2,.inr ud,?_⟩
      rw [← List.append_assoc,run_append c (xs++us)]
      exact AtPeg.final _ _ _
    · exact ⟨U,step.1.symm,uq,ud,.inl rfl,[(m,U)],vs,rfl,by simp [run,place]⟩
  obtain ⟨R,rp,rq,rd,pos,v⟩ := target
  obtain ⟨L,⟨lp,lq⟩,ld,lr⟩ := thirdOutside P Q D R
  have lu : L ≠ U := by rcases pos with e | e <;> omega
  refine ⟨us,ws,U,R,L,rfl,h,hm,lp.symm,lq,ld,step.1,lu,uq,step.2,?_,⟨_,List.mem_cons_self,rfl⟩,v⟩
  intro i
  rw [List.append_assoc]
  exact fiveCover rp rq lr.symm rd h.ne lp.symm h.pd lq.symm h.dq.symm ld
    (h.clear i).1 (off_after h.off i (h.away i)) (h.clear i).2

def Relevant (c : Board n 5) (xs ys zs : List (Move n 5)) (B : Fin n → Prop)
    (P L : Fin 5) (i : Fin n) : Prop :=
  (¬B i ∧ AtPeg c (xs++ys++zs) i L) ∨
    (AtPeg c xs i P ∧ AtPeg (run c xs) (ys++zs) i L)

structure Route (c : Board n 5) (xs ys zs : List (Move n 5)) (B : Fin n → Prop)
    (P Q I D U R L : Fin 5) (m : Fin n) (r : Nat) : Prop
    extends Window c xs ys zs B P Q I D U R L m where
  bound : r ≤ m.val
  miss : ∀ i : Fin n, r ≤ i.val → i.val < m.val → ¬ Relevant c xs ys zs B P L i
  hit : r = 0 ∨ ∃ i : Fin n, r = i.val+1 ∧ Relevant c xs ys zs B P L i

def ExceptionAt (c : Board n 5) (xs : List (Move n 5)) (B : Fin n → Prop)
    (P : Fin 5) (r : Nat) (e : Fin n) : Prop := r ≤ e.val ∧ B e ∧ ¬AtPeg c xs e P

namespace Route
variable (h : Route c xs ys zs B P Q I D U R L m r)
include h

theorem path : LegalPath c (xs++ys++zs) := by rw [List.append_assoc]; exact h.legal
theorem avoid : Avoids Q (word c (xs++ys++zs)) := by rw [List.append_assoc]; exact h.off
theorem last (i) : run c (xs++ys++zs) i ≠ P ∧ run c (xs++ys++zs) i ≠ D := by
  rw [List.append_assoc]; exact h.clear i

theorem exception {e} (he : ExceptionAt c xs B P r e) :
    ∃ z, B z ∧ e < z ∧ AtPeg c xs z P ∧ run c xs e = I ∧ ∀ i, B i → i = e ∨ i = z := by
  obtain ⟨_,be,no⟩ := he
  obtain ⟨z,bz,lt,v⟩ := (h.eligible _ be).resolve_left no
  exact ⟨z,bz,lt,v,(h.middle e).resolve_right (fun eq => no ⟨_,[],by simp,eq⟩),
    count_exhausted be bz (Fin.ne_of_lt lt) h.size⟩

theorem initial {d : Fin n} (rel : Relevant c xs ys zs B P L d) :
    ∃ us vs, xs = us++vs ∧ run c us d = P ∧
      AtPeg (run c us) (vs++ys++zs) d L ∧ (B d ∨ us = []) := by
  by_cases b : B d
  · obtain ⟨⟨us,vs,eq,v⟩,onL⟩ := rel.resolve_left (fun a => a.1 b)
    rw [eq,run_append] at onL
    exact ⟨us,vs,eq,v,by rw [List.append_assoc]; exact onL.suffix,.inl b⟩
  · refine ⟨[],xs,rfl,h.tower _ b,?_,.inr rfl⟩
    rcases rel with ⟨_,hl⟩ | ⟨_,hl⟩
    · exact hl
    · rw [List.append_assoc]; exact hl.suffix

theorem beforeMiddle {d : Fin n} (rd : r = d.val+1)
    (split : xs++ys = as++bs)
    (idle : B d ∨ ¬Visits as d)
    {e : Fin n} (he : ExceptionAt c xs B P r e) : AtPeg (run c as) bs e I := by
  obtain ⟨z,bz,lt,v,onI,ex⟩ := h.exception he
  have er := he.1
  have nb : ¬B d := by intro bd; have := ex d bd; omega
  have init := h.tower d nb
  have fixed := idle.resolve_left nb
  rcases List.append_eq_append_iff.mp split with ⟨us,eqa,_⟩ | ⟨us,eqx,eqb⟩
  · have still : ¬Visits xs d := by
      rw [eqa,visits_append] at fixed
      exact fun u => fixed (.inl u)
    obtain ⟨ls,rs,eq,atP⟩ := v
    have l := ((legalPath_append ..).mp h.legal).1
    rw [eq] at l still
    have away := blocked_larger_stays_off c (show d < z by omega) ls
      ((legalPath_append ..).mp l).1 (fun a ha eq => still ⟨a,List.mem_append_left _ ha,eq⟩)
      (fun eq => h.extraAway _ bz (eq.trans init))
    exact False.elim (away (atP.trans init.symm))
  · rw [eqx,run_append] at onI
    exact ⟨us,ys,eqb,onI⟩

theorem lowerStart (t : Nat) :
    ∃ as bs, xs++ys = as++bs ∧
      2^(t+1)*count (Ordinary B r) ≤ work (fun i => i.val < r) as +
        2^(t+1)*(tri (t+1)+1) ∧
      Covers r (bs++zs) ∧
      ∀ e, ExceptionAt c xs B P r e → AtPeg (run c as) bs e I := by
  have hr := h.bound
  rcases h.hit with r0 | ⟨d,rd,rel⟩
  · have emp : count (Ordinary B r) = 0 := count_zero (fun i h => by have := h.1; omega)
    refine ⟨[],xs++ys,rfl,by simp [emp],fun i lt => by omega,?_⟩
    intro e he
    obtain ⟨_,_,_,_,onI,_⟩ := h.exception he
    exact ⟨xs,ys,rfl,onI⟩
  obtain ⟨us,vs,eq,atP,onL,init⟩ := h.initial rel
  have endP := (h.before d (by omega)).1
  rw [eq,List.append_assoc,run_append] at endP
  obtain ⟨ls,F,rs,eqs,fix,start⟩ := departure atP endP
  let as := us++ls
  let bs := (d,F)::rs
  have split : xs++ys = as++bs := by simp [as,bs,eq,eqs]
  have l := h.path
  have off := h.avoid
  rw [split,List.append_assoc] at l off
  have orig : run c as d = P := by rw [show as = us++ls from rfl,run_append]; exact start
  have lo := beforeDeparture t (B := B) (xs := as) (ys := rs++zs) l off h.ne h.tower orig
  rw [← rd] at lo
  refine ⟨as,bs,split,lo,?_,fun e => h.beforeMiddle (e := e) rd split ?_⟩
  · have seen : AtPeg (run c as) (bs++zs) d L := by
      rw [eqs,List.append_assoc] at onL
      rw [show as = us++ls from rfl,run_append]
      exact onL.split.resolve_left (fun earlier => h.pl
        (atP.symm.trans (earlier.start_of_idle (fun ⟨a,ha,e⟩ => fix a ha e))))
    have vd : Visits (bs++zs) d := ⟨_,List.mem_cons_self,rfl⟩
    have vm : Visits (bs++zs) m := (visits_append ..).mpr (.inr h.move)
    have reach := h.reach
    rw [split,run_append] at reach
    intro i lt
    by_cases e : i = d
    · exact e.symm ▸ vd
    have endAt := h.ends i
    rw [split,List.append_assoc,run_append] at endAt
    have tail := ((legalPath_append ..).mp l).2
    rcases endAt with onR | onL
    · exact reach.suffix.activation tail (by omega) vm onR
    · exact seen.activation tail (by omega) vd onL
  · exact init.imp_right (fun u => by
      rw [show as = us++ls from rfl,u,List.nil_append]
      exact fun ⟨m,hm,e⟩ => fix m hm e)

end Route
end Hanoi.Replay

end ModHanoiReplayWindow

section ModHanoiReplayRoute

/-! Finish the clearing estimate by handling the possible inactive
upper disk. If the other target is I, one extra transfer pays for it.
Otherwise we retain its arrival on the other target. -/
namespace Hanoi.Replay
open Essential IntervalBound GrosuCut

variable {n r k : Nat} {P Q I D U L R : Fin 5} {m : Fin n}
  {c : Board n 5} {xs ys zs as bs : List (Move n 5)} {B A : Fin n → Prop}

def Band (r k : Nat) (i : Fin n) := r ≤ i.val ∧ i.val < k

theorem count_band (hr : r ≤ k) (hk : k ≤ n) :
    r + count (Band (n := n) r k) = k := by
  have eq : count (fun i : Fin n => i.val < k) =
      count (fun i : Fin n => i.val < r) + count (Band (n := n) r k) := by
    apply count_union_disjoint
    · intro i; unfold Band; omega
    · intro i h v; have := v.1; omega
  rwa [count_lt hk,count_lt (Nat.le_trans hr hk),eq_comm] at eq

theorem count_upper (hr : r ≤ n) : r + count (fun i : Fin n => r ≤ i.val) = n := by
  have eq := count_compl (fun i : Fin n => i.val < r)
  rw [count_lt hr] at eq
  simpa using eq

def MovingBand (B : Fin n → Prop) (r : Nat) (m : Fin n) (i : Fin n) :=
  Band r m.val i ∧ ¬B i

namespace Route

variable (h : Route c xs ys zs B P Q I D U R L m r)
include h

theorem ordinaryCount :
    n-count B+1 ≤ count (Ordinary B r) + count (MovingBand B r m) + 2 := by
  have hr := h.bound
  have eq : count (Ordinary B m.val) =
      count (Ordinary B r) + count (MovingBand B r m) := by
    apply count_union_disjoint
    · intro i
      unfold Ordinary MovingBand Band
      by_cases b : B i <;> simp [b]; omega
    · intro i h v; have := v.1.1; have := h.1; omega
  have step := ordinary_step B m
  rw [h.top,eq] at step
  have all := count_ordinary (B := B) (r := n) (fun i _ => i.isLt) (Nat.le_refl _)
  omega

theorem ordinaryTransfer : 2^(count (MovingBand B r m))-1 ≤ work (MovingBand B r m) (xs++ys) := by
  have off := h.avoid
  rw [word_append] at off
  apply transferPrice ((legalPath_append ..).mp h.path).1 off.parts.1
    h.ne h.pl h.lq h.pu h.lu h.uq
  · exact fun i hi => h.tower _ hi.2
  · exact fun i hi v => h.miss i hi.1.1 hi.1.2 (.inl ⟨hi.2,v.front zs⟩)
  · exact fun i hi => h.before i hi.1.2

theorem lateMiss (i : Fin n) (ge : r ≤ i.val) (lt : i < m)
    (seen : AtPeg c xs i P) : ¬AtPeg (run c xs) (ys++zs) i L :=
  fun v => h.miss i ge lt (.inr ⟨seen,v⟩)

theorem finalMove (i : Fin n) (lt : i < m)
    (fin : run c (xs++ys++zs) i = R) : Visits zs i := by
  rw [run_append] at fin
  exact h.reach.activation ((legalPath_append ..).mp h.path).2 lt h.move fin

theorem inactive {e : Fin n} (ge : r ≤ e.val) (no : ¬Visits zs e) :
    ExceptionAt c xs B P r e ∧ run c (xs++ys) e = L := by
  have top := h.top
  have ne : e ≠ m := fun eq => no (eq.symm ▸ h.move)
  have lt : e < m := by omega
  have onL := (h.ends e).resolve_left (fun eq => no (h.finalMove e lt eq))
  have b : B e := Classical.byContradiction (fun bad =>
    h.miss _ ge lt (.inl ⟨bad,_,[],by simp,onL⟩))
  have miss : ¬AtPeg c xs e P := by
    intro v
    rw [List.append_assoc,run_append] at onL
    exact h.lateMiss _ ge lt v ⟨_,[],by simp,onL⟩
  rw [run_append,run_stationary _ _ _ (fun a ha e => no ⟨a,ha,e⟩)] at onL
  exact ⟨⟨ge,b,miss⟩,onL⟩

theorem seenOthers {e : Fin n} (he : ExceptionAt c xs B P r e)
    (i : Fin n) (ne : i ≠ e) : AtPeg c xs i P := by
  by_cases b : B i
  · obtain ⟨z,_,_,v,_,ex⟩ := h.exception he
    exact ((ex i b).resolve_left ne).symm ▸ v
  · exact ⟨[],xs,rfl,h.tower _ b⟩

theorem othersMove {e : Fin n} (he : ExceptionAt c xs B P r e)
    (i : Fin n) (ge : r ≤ i.val) (ne : i ≠ e) : Visits zs i := by
  apply Classical.byContradiction
  intro no
  exact (h.inactive ge no).1.2.2 (h.seenOthers he i ne)

theorem extraCount {e : Fin n} (he : ExceptionAt c xs B P r e) :
    n-count B+1+1 ≤ count (Ordinary B r) +
      count (fun i => Band r m.val i ∧ i ≠ e) + 2 := by
  obtain ⟨z,bz,lt,_,_,ex⟩ := h.exception he
  have er := he.1
  have top := h.top
  have b := count_at_least_two he.2.1 bz (Fin.ne_of_lt lt)
  have lo : count (Ordinary B r) = r := by
    apply Eq.trans _ (count_lt (show r ≤ n by omega))
    apply count_congr
    intro i
    exact ⟨fun a => a.1,fun a => ⟨a,fun bi => by have := ex _ bi; omega⟩⟩
  have hi := count_band (n := n) h.bound (Nat.le_of_lt m.isLt)
  have removed := count_remove (A := Band r m.val) (i := e) ⟨er,by omega⟩
  omega

theorem extraTransfer {e : Fin n} (he : ExceptionAt c xs B P r e) (li : L = I) :
    2^count (fun i => Band r m.val i ∧ i ≠ e)-1 ≤
      work (fun i => Band r m.val i ∧ i ≠ e) (xs++ys) := by
  let A := fun i => Band r m.val i ∧ i ≠ e
  have off := h.off
  rw [word_append,word_append] at off
  have miss (i) (hi : A i) := h.lateMiss i hi.1.1 hi.1.2 (h.seenOthers he i hi.2)
  rw [work_append]
  apply Nat.le_trans _ (Nat.le_add_left ..)
  have l := ((legalPath_append ..).mp h.legal).2
  apply transferPrice ((legalPath_append ..).mp l).1 off.parts.2.parts.1
    h.ne h.pl h.lq h.pu h.lu h.uq
  · intro i hi
    exact (h.middle i).resolve_left (fun eq => miss _ hi ⟨[],_,rfl,eq.trans li.symm⟩)
  · exact fun i hi v => miss i hi (v.front _)
  · intro i hi
    rw [← run_append]; exact h.before _ hi.1.2

theorem noLaterL {e : Fin n} (he : ExceptionAt c xs B P r e)
    (stay : run c (xs++ys) e = L) (idle : ¬Visits zs e) :
    Avoids L (high r (run c (xs++ys)) zs ++ [edge P D]) := by
  have top := h.top
  have l := ((legalPath_append ..).mp h.path).2
  have lock := locked e (r := m.val) (by omega) _ _ l idle
  rw [stay] at lock
  refine (avoids_band lock ?_).append (Avoids.single h.pl h.ld.symm)
  intro i ge lt v onL
  have ne : i ≠ e := fun eq => idle (eq ▸ v)
  rw [run_append] at onL
  exact h.lateMiss _ ge lt (h.seenOthers he i ne) onL.suffix

theorem finish {g j : Nat} (t : Nat) (A : Fin n → Prop)
    (ge : ∀ i, A i → r ≤ i.val)
    (paid : 2^count A-1 ≤ work A (xs++ys))
    (cnt : n-count B+1+g ≤ count (Ordinary B r)+count A+2)
    (enough : n+1 ≤ r+j+g)
    (save : ∀ as bs, xs++ys = as++bs →
      (∀ e, ExceptionAt c xs B P r e → AtPeg (run c as) bs e I) →
      LegalPath (run c as) (bs++zs) →
      (∀ i, run (run c as) (bs++zs) i ≠ P ∧ run (run c as) (bs++zs) i ≠ D) →
      Saves j (high r (run c as) bs ++
        (high r (run c (as++bs)) zs ++ [edge P D])) (work A bs)) :
    Clearing t B P D c (xs++ys++zs) := by
  obtain ⟨as,bs,eq,low,lo,mid⟩ := h.lowerStart t
  have leg := h.path
  have clear := h.last
  rw [eq] at leg clear paid ⊢
  refine Savings.combine (Nat.le_trans h.bound (Nat.le_of_lt m.isLt)) (count_le B)
    leg h.pd clear lo ge low paid (save as bs eq mid ?_ ?_) enough cnt
  · rw [List.append_assoc] at leg
    exact ((legalPath_append ..).mp leg).2
  · rw [List.append_assoc,run_append] at clear
    exact clear


theorem full (t : Nat) (all : ∀ i : Fin n, r ≤ i.val → Visits zs i) :
    Clearing t B P D c (xs++ys++zs) := by
  have sz := count_upper (Nat.le_trans h.bound (Nat.le_of_lt m.isLt))
  refine h.finish (g := 0) (j := count (fun i : Fin n => r ≤ i.val)+1)
    t (MovingBand B r m) (fun i hi => hi.1.1) h.ordinaryTransfer h.ordinaryCount
    (by omega) ?_
  intro as bs _ _ leg clear
  rw [run_append]
  exact upperSave leg h.pd clear (fun i hi => hi.1.1) (fun i hi => hi) all

theorem skipExtra (t : Nat) {e : Fin n} (he : ExceptionAt c xs B P r e) (li : L = I) :
    Clearing t B P D c (xs++ys++zs) := by
  have sz := count_upper (Nat.le_trans h.bound (Nat.le_of_lt m.isLt))
  have minus := count_remove (A := fun i => r ≤ i.val) (i := e) he.1
  refine h.finish (g := 1) (j := count (fun i => r ≤ i.val ∧ i ≠ e)+1) t _
    (fun i hi => hi.1.1) (h.extraTransfer he li) (h.extraCount he) (by omega) ?_
  intro as bs _ _ leg clear
  rw [run_append]
  exact upperSave leg h.pd clear (fun i hi => hi.1.1) (fun i hi => hi.1)
    (fun i hi => h.othersMove he i hi.1 hi.2)

theorem park (t : Nat) {e : Fin n} (he : ExceptionAt c xs B P r e)
    (stay : run c (xs++ys) e = L) (idle : ¬Visits zs e) (li : L ≠ I) :
    Clearing t B P D c (xs++ys++zs) := by
  have sz := count_upper (Nat.le_trans h.bound (Nat.le_of_lt m.isLt))
  have minus := count_remove (A := fun i => r ≤ i.val) (i := e) he.1
  refine h.finish (g := 0) (j := 1+(count (fun i => r ≤ i.val ∧ i ≠ e)+1))
    t (MovingBand B r m) (fun i hi => hi.1.1) h.ordinaryTransfer h.ordinaryCount
    (by omega) ?_
  intro as bs eq mid leg clear
  have off := h.noLaterL he stay idle
  rw [eq,run_append] at stay off
  have v := mid e he
  have mv : Visits bs e := by
    apply Classical.byContradiction
    intro no
    rw [run_stationary _ _ _ (fun a ha eq => no ⟨a,ha,eq⟩)] at stay
    exact li (stay.symm.trans (v.start_of_idle no))
  obtain ⟨ls,rs,split,onI⟩ := v
  have arrive : ∃ F, F ≠ L ∧ edge F L ∈ high r (run c as) bs := by
    rw [split,run_append] at stay
    obtain ⟨F,ne,mem⟩ := arrivalLetter he.1 (fun eq => li (eq.symm.trans onI)) stay
    rw [split,high_append]
    exact ⟨F,ne,List.mem_append_right _ mem⟩
  obtain ⟨F,ne,mem⟩ := arrive
  rw [run_append]
  exact parkedSave leg h.pd clear (fun i hi => hi.1.1) (fun i hi => hi.1)
    (fun i hi => h.othersMove he i hi.1 hi.2) mem ne mv he.1
    (fun a => a.2 he.2.1) off

theorem price (t : Nat) : Clearing t B P D c (xs++ys++zs) := by
  by_cases bad : ∃ i : Fin n, r ≤ i.val ∧ ¬ Visits zs i
  · obtain ⟨e,ge,idle⟩ := bad
    obtain ⟨he,stay⟩ := h.inactive ge idle
    by_cases li : L = I
    · exact h.skipExtra t he li
    · exact h.park t he stay idle li
  · exact h.full t (fun i ge => Classical.byContradiction (fun idle => bad ⟨i,ge,idle⟩))

end Route

theorem observation_price : ObservationPrice := by
  intro n c xs ys B P Q I D h t
  match n with
  | 0 =>
    have b : count B = 0 := Nat.eq_zero_of_le_zero (count_le B)
    rw [b]
    apply Score.empty
    have tr : 1 ≤ tri (t+2) :=
      Nat.le_trans (show 1 ≤ tri 2 by decide) (FrameLevels.tri_mono (by omega))
    have pay := Nat.mul_le_mul_left (2^(t+1)) tr
    simp only [towerCharge,Nat.mul_add,Nat.mul_one,Nat.mul_zero,Nat.zero_sub,Nat.zero_add]
    omega
  | k+1 =>
    let m := Fin.last k
    rcases h.middle m with onI | onP
    · exact h.firstGroup t (m := m) rfl onI
    obtain ⟨us,vs,U,R,L,eq,w⟩ := h.window (m := m) rfl onP
    obtain ⟨r,hr,miss,hit⟩ := topRank m.val (Relevant c xs us vs B P L)
    have route : Route c xs us vs B P Q I D U R L m r := ⟨w,hr,miss,hit⟩
    rw [eq,← List.append_assoc]
    exact route.price t

end Hanoi.Replay

end ModHanoiReplayRoute

section ModHanoiReplayFiveExact

/-! Five-peg Frame–Stewart optimality and the exact essential cost.
The proof uses the replay inequalities and does not require a finite
search, a numerical cutoff or an outside four-peg result. -/
namespace Hanoi.Replay
open Essential Propagation

theorem mixed_price : MixedPrice := observation_price.mixed

theorem right_price : RightPrice := mixed_price.rightPrice

theorem qFive : QFive := right_price.sufficesForQ

/-- Exact five-peg essential cost from four disks on. -/
theorem five_grosu (n : Nat) (hn : 4 ≤ n) :
    EssentialLowerBound n 5 ((frameFive n + 9)/4) ∧
    ChangingPath n 5 ((frameFive n + 9)/4) ∧ (frameFive n + 9) % 4 = 0 :=
  qFive.grosu n hn

theorem five_distance (n : Nat) : distance 2 n = frameFive n :=
  qFive.distance_eq n

theorem five_frame_stewart (n : Nat) :
    TowerLowerBound n 5 (frameFive n) ∧
    ∀ a b : Fin 5, Reach (n := n) (fun _ => a) (fun _ => b) (frameFive n) :=
  qFive.frame_stewart n

/-- Direct formulation for any pair of distinct pegs. The first
conjunct gives a legal path of precisely the stated length. The
second applies to every legal path with those endpoints. -/
theorem five_exact (n : Nat) (a b : Fin 5) (ab : a ≠ b) :
    (∃ ms : List (Move n 5), LegalPath (fun _ => a) ms ∧
      run (fun _ => a) ms = (fun _ => b) ∧ ms.length = frameFive n) ∧
    (∀ ms : List (Move n 5), LegalPath (fun _ => a) ms →
      run (fun _ => a) ms = (fun _ => b) → frameFive n ≤ ms.length) := by
  obtain ⟨lower,upper⟩ := five_frame_stewart n
  obtain ⟨ms,leg,last,len⟩ := upper a b
  exact ⟨⟨ms,leg,last,Nat.le_antisymm len (lower a b ab ms leg last)⟩,lower a b ab⟩

/-- A path attaining the essential cost and the matching universal
lower bound, with no division or rounding in the statement. -/
theorem five_essential_exact (n : Nat) (hn : 4 ≤ n) :
    (∃ (c : Board n 5) (ms : List (Move n 5)), LegalPath c ms ∧
      (∀ i, Visits ms i) ∧ 4*ms.length = frameFive n + 9) ∧
    (∀ (c : Board n 5) (ms : List (Move n 5)), LegalPath c ms →
      (∀ i, Visits ms i) → frameFive n + 9 ≤ 4*ms.length) := by
  obtain ⟨lower,upper,div⟩ := five_grosu n hn
  obtain ⟨c,d,_,diff,ms,leg,last,len⟩ := upper 0
  have all (i) : Visits ms i := by
    apply Classical.byContradiction
    intro no
    have fixed := run_stationary c i ms (fun a ha e => no ⟨a,ha,e⟩)
    rw [last] at fixed
    exact diff _ fixed.symm
  refine ⟨⟨c,ms,leg,all,by have := lower c ms leg all; omega⟩,?_⟩
  intro u xs path moves
  have := lower u xs path moves
  omega

end Hanoi.Replay

end ModHanoiReplayFiveExact

section ModHanoiReplayGeneral

/-! Slope induction for any number of pegs. We use i = p - 3 and
t = L - 4. The price at t upgrades the slope 2^(t+1) to 2^(t+2).
Neither the number of replay disks nor the preassigned initial segment length
is bounded by the number of original disks. -/
namespace Hanoi.Replay

open Essential Propagation IntervalBound

/-- The replay may be required to lie entirely after a initial segment
avoiding a peg. All initial segment letters still count towards the price. -/
theorem Support.suffix {p n μ K D : Nat} {U V : Word p} {P : Fin p}
    (s : Support p μ K) (hp : 2 ≤ p) (q : PairPrice p μ D)
    (play : Plays n (U ++ V)) (off : Avoids P U) :
    Score μ V (2*μ*n) (K+D+1+U.length) := by
  obtain ⟨f,sz⟩ := fork_after hp play off
  have suffix : word f.v f.ys <:+ V :=
    suffix_trim f.suf (by rwa [length_word])
  obtain ⟨j,Y,ok,inc,price⟩ := f.rightPrice s q
  rw [List.length_append] at price
  exact ⟨j,Y,ok,inc.trans suffix.sublist,by omega⟩

namespace General

/-- Deficit of the essential supporting line of slope 2^(t+1). -/
def K : Nat → Nat → Nat
  | 0, t => threeDeficit t
  | i+1, 0 => tri (i+3)
  | i+1, t+1 => 2*K (i+1) t + (K i (t+1) + (i+2)) + 1

def charge : Nat → Nat → Nat
  | 0, t => 2*2^(t+1)
  | i+1, t => K i (t+1) + (i+2)

def Price (i t : Nat) := PairPrice (i+3) (2^(t+1)) (charge i t)

def AllPrices (i : Nat) := ∀ t, Price i t

theorem step (i t : Nat) :
    K i (t+1) = 2*K i t + charge i t + 1 := by
  cases i <;> simp only [K,charge,threeDeficit]

theorem seed (i : Nat) : K i 0 = tri (i+2) := by
  cases i with
  | zero => rw [K]; decide
  | succ i => rw [K]

theorem scale (t n : Nat) : 2^(t+3)*n = 4*(2^(t+1)*n) := by
  rw [show t+3=t+1+2 by omega,Nat.pow_add,show 2^2=4 by decide]
  ac_rfl

theorem exact_constant (i t : Nat) :
    4*K i t + base i (t+3) + 2*i+5 = 2^(t+3)*start i (t+3) := by
  induction i generalizing t with
  | zero =>
    rw [K,base,start,scale,show t+3=t+2+1 by omega,Nat.mul_add,Nat.mul_one]
    have h := three_exact t
    have pow : 2^(t+2+1) = 4*2^(t+1) := by simpa using scale t 1
    rw [pow]
    have := Nat.two_pow_pos (t+1)
    omega
  | succ i lower =>
    induction t with
    | zero =>
      have ⟨_,_,_,_,s,b⟩ := early_levels (i+1)
      rw [seed]
      simp only [Nat.zero_add,show (2:Nat)^3=8 by decide]
      omega
    | succ t ih =>
      have h := lower (t+1)
      rw [show t+1+3=t+3+1 by omega] at h ⊢
      rw [step,charge,base,start,Nat.mul_add (2^(t+3+1))]
      have twice : 2^(t+3+1)*start (i+1) (t+3) = 2*(2^(t+3)*start (i+1) (t+3)) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [twice]
      omega

theorem line (i t : Nat) (prices : ∀ j, j < t → Price i j) :
    Support (i+3) (2^(t+1)) (K i t) := by
  induction t with
  | zero =>
    intro n c xs leg all
    rw [seed]
    have count := Grosu.twice_minus_pairs n (i+2) c xs leg all
    change 2*n ≤ xs.length + tri (i+2)
    omega
  | succ t ih =>
    have old : Support (i+3) (2^(t+1)) (K i t) := @ih (fun j hj => prices j (by omega))
    rw [step,Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2]
    intro n c xs leg all
    exact old.double (by omega) (prices t (by omega)) c xs leg all

theorem cell (i t e : Nat) (prices : ∀ j, j < t → Price i j)
    (c : Board (start i (t+3)+e) (i+3)) (xs : List (Move (start i (t+3)+e) (i+3)))
    (leg : LegalPath c xs) (all : ∀ j, Visits xs j) :
    cost i (t+3) e + 2*i+5 ≤ 4*xs.length := by
  have h := line i t prices c xs leg all
  have exactK := exact_constant i t
  rw [Nat.mul_add] at h
  rw [scale] at exactK
  rw [cost,scale]
  omega

theorem essential (i t e : Nat) (room : e ≤ width i (t+3))
    (prices : ∀ j, j < t → Price i j) :
    ∃ f, ChangingPath (start i (t+3)+e) (i+3) f ∧
      4*f = cost i (t+3) e + 2*i+5 ∧
      EssentialLowerBound (start i (t+3)+e) (i+3) f := by
  obtain ⟨f,path,up⟩ := essential_frame_upper i (t+1) e room
  have lower : EssentialLowerBound (start i (t+3)+e) (i+3)
      ((cost i (t+3) e + 2*i+8)/4) := by
    intro c xs leg all
    have := cell i t e prices c xs leg all
    omega
  have := path.lower_le (⟨0,by omega⟩ : Fin (i+3)) lower
  change 4*f+1 ≤ cost i (t+3) e + 2*(i+3) at up
  have eq : f = (cost i (t+3) e + 2*i+8)/4 := by omega
  exact ⟨f,path,by omega,eq.symm ▸ lower⟩

/-- A finite initial segment of the prices proves the corresponding
tower cell. In particular a failure at this cell needs a strictly
earlier missing price. -/
theorem tower_cell (i t e : Nat) (room : e ≤ width i (t+2))
    (prices : ∀ j, j < t → Price i j) :
    distance i (start i (t+2)+e) = cost i (t+2) e := by
  apply tower_of_sharp_essential i (t+1) e ((cost i (t+3) e+2*i+8)/4) room
  · intro c xs leg all
    have := cell i t e prices c xs leg all
    omega
  · rw [show t+1+2=t+3 by omega]; omega

theorem cell_exists (i n : Nat) (hn : start i 2 ≤ n) :
    ∃ t e, n = start i (t+2)+e ∧ e < width i (t+2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => exact ⟨0,0,rfl,width_pos _ _⟩
  | succ k ih =>
    obtain ⟨t,e,eq,room⟩ := ih (by omega)
    rw [← Nat.add_assoc,eq]
    by_cases full : e+1 = width i (t+2)
    · refine ⟨t+1,0,?_,width_pos ..⟩
      rw [show t+1+2=t+2+1 by omega,next_start i (t+2)]
      omega
    · exact ⟨t,e+1,rfl,by omega⟩

/-- Every legal transfer has at least the cost of the cheapest
Frame–Stewart split plan. The proof is conditional only on the
two-arm prices at this same peg count. -/
theorem frame_stewart (i n : Nat) (h : AllPrices i) :
    Plan i n (distance i n) ∧ (∀ f, Plan i n f → distance i n ≤ f) ∧
    TowerLowerBound n (i+3) (distance i n) := by
  refine ⟨?_,(fun f plan => (distance_spec i n).2 f plan.transfer),tower_lower i n⟩
  by_cases low : n ≤ tri (i+2)
  · obtain ⟨l,e,rfl,room,paid⟩ := optimal_through_pairs i n low
    rw [paid]
    exact cell_plan i l e room
  · have ⟨_,_,_,_,size,_⟩ := early_levels i
    have next : start i 3 = start i 2 + width i 2 := next_start i 2
    obtain ⟨t,e,rfl,room⟩ := cell_exists i n (by omega)
    rw [tower_cell i t e (Nat.le_of_lt room) (fun j _ => h j)]
    exact cell_plan _ _ _ (Nat.le_of_lt room)

/-- Agreement with the proved three-, four- and five-peg prices. -/
theorem three : AllPrices 0 := by
  intro t
  unfold Price
  rw [charge]
  intro m
  exact pairThree _

theorem four : AllPrices 1 := by
  intro t
  have h := three_exact (t+1)
  rw [show t+1+2 = t+3 by omega, Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2] at h
  have eq : charge 1 t = 2*2^(t+1)*(t+3)+1 := by
    rw [charge,K]; omega
  unfold Price
  rw [eq]
  intro m
  exact pairFour t

theorem five : AllPrices 2 := by
  intro t
  have h := exact_constant 1 (t+1)
  rw [baseFour,startFour] at h
  have fourK := four_deficit_exact (t+1)
  have eqK : K 1 (t+1) = fourDeficit (t+1) := by omega
  have eq : charge 2 t = 2^(t+2)*(tri (t+3)+1)+1 := by
    have line := four_price_constant (t+1)
    rw [show t+1+3=t+3+1 by omega,show t+1+4=t+3+2 by omega,
      tri_succ (t+3+1),tri_succ (t+3),Nat.mul_assoc 2] at line
    rw [charge,eqK]
    rw [show t+1+1=t+2 by omega] at line
    simp only [Nat.mul_add,Nat.mul_one] at line ⊢
    omega
  unfold Price
  rw [eq]
  intro m
  exact qFive t

theorem five_K (t : Nat) : K 2 t = deficit t := by
  have h := exact_constant 2 t
  rw [baseFive,startFive] at h
  have f := deficit_exact t
  omega

/-- The constant in the single-arm estimate. -/
def A (i t : Nat) := K i t + charge i t + 1

theorem adjacent (i l : Nat) :
    base i (l+1) = cost i l (width i l) := by
  have a := (optimal_split_cost i l (width i l) (Nat.le_refl _)).2
  have b := (optimal_split_cost i (l+1) 0 (Nat.zero_le _)).2
  rw [← next_start] at a
  rw [Nat.add_zero] at b
  have h := cell_plan i (l+1) 0 (Nat.zero_le _)
  have g := cell_plan i l (width i l) (Nat.le_refl _)
  rw [Nat.add_zero] at h
  rw [← next_start] at g
  have left := b _ g
  have right := a _ h
  simpa only [cost,Nat.mul_zero,Nat.add_zero] using Nat.le_antisymm left right

theorem free_constant (i t : Nat) : A i t = 2^(t+1)*start i (t+4) := by
  have h := exact_constant i t
  have k := exact_constant i (t+1)
  rw [step,show t+1+3=t+3+1 by omega,adjacent,cost,Nat.pow_succ 2 (t+3)] at k
  have prev : 2^(t+3) * start i (t+3+1) =
      2^(t+3)*start i (t+3) + 2^(t+3)*width i (t+3) := by
    rw [next_start i (t+3),Nat.mul_add]
  rw [Nat.mul_comm (2^(t+3)) 2,Nat.mul_assoc 2] at k
  have coeff : 2^(t+3)*start i (t+3+1) = 4*(2^(t+1)*start i (t+4)) := scale t _
  unfold A
  omega

/-- Two free arms lose precisely the deficit on the common pegs. -/
theorem overlap_constant (i t : Nat) :
    2*A (i+1) t = charge (i+2) t + K i (t+1) := by
  unfold A
  rw [charge,charge,step (i+1),charge]
  omega

end General
end Hanoi.Replay

end ModHanoiReplayGeneral

section ModHanoiTowerClip

/-! A tower and an essential path on the same number of disks.
Peel off the smallest of the maximum visitors to the occupied pegs.
The input path need not be shortest. -/
namespace Hanoi.Replay
open Essential GrosuCut Propagation

variable {n p r C : Nat} {g : Nat → Nat}

/-- Four times the savings on a tower word, plus a constant, pays
for g(n). The replay must still move all n disks. -/
def TowerClip (p : Nat) (g : Nat → Nat) (C : Nat) : Prop :=
  ∀ {n} {P : Fin p} {W : Word p}, Tower n P W →
    ∃ V, Plays n V ∧ V.Sublist W ∧ 4*V.length + g n ≤ 4*W.length + C

theorem avoid_high {c : Board n p} {xs : List (Move n p)} {L : Fin p}
    (off : ∀ j, r ≤ j.val → ¬AtPeg c xs j L) : Avoids L (high r c xs) := by
  induction xs generalizing c with
  | nil => simp [high,Avoids]
  | cons a xs ih =>
    have tail := ih (c := place c a.1 a.2) (fun j h t => off j h (atPeg_cons.mpr (.inr t)))
    simp only [high]
    split
    · exact tail
    next ge =>
      have no := off a.1 (by omega)
      have src : c a.1 ≠ L := fun h => no (atPeg_cons.mpr (.inl h))
      have dst : a.2 ≠ L := fun h =>
        no (atPeg_cons.mpr (.inr ⟨[],xs,rfl,by simp [run,place,h]⟩))
      exact (Avoids.single src dst).append tail

/-- Every occupied final peg has had a visitor at least as large as d,
and one of these pegs has never seen any larger visitor. -/
theorem visitor_cut (c : Board n p) (P X : Fin p) (m : Fin n) (xs : List (Move n p))
    (cm : c m = P) (last : m.val+1 = n) (pos : 0 < m.val)
    (idle : ¬Visits xs m)
    (clear : ∀ j, j < m → run c xs j ≠ P ∧ run c xs j ≠ X) :
    ∃ (d : Fin n) (L : Fin p), d < m ∧ L ≠ P ∧ L ≠ X ∧
      (∀ j, d < j → ¬AtPeg c xs j L) ∧
      ∀ j, j < m → ∃ k, d ≤ k ∧ k < m ∧
        AtPeg c xs k (run c xs j) := by
  let F (u : Nat) := ∃ j, j < m ∧ ∀ k, AtPeg c xs k (run c xs j) → k.val ≤ u
  have top (j) (lt : j < m) : ∃ k, k < m ∧ AtPeg c xs k (run c xs j) ∧
      ∀ i, AtPeg c xs i (run c xs j) → i ≤ k := by
    obtain ⟨r,_,above,h⟩ := topRank n (fun i => AtPeg c xs i (run c xs j))
    rcases h with rfl | ⟨k,rfl,v⟩
    · exact False.elim (above j (Nat.zero_le _) j.isLt (AtPeg.final ..))
    have ne : k ≠ m := by
      intro eq
      subst k
      exact (clear j lt).1 ((v.start_of_idle idle).symm.trans cm)
    exact ⟨k,by omega,v,fun i seen => Nat.le_of_not_gt (fun gt => above i gt i.isLt seen)⟩
  obtain ⟨u,⟨j,lt,up⟩,min⟩ := least_witness (A := F)
    ⟨n,⟨0,by omega⟩,pos,fun k _ => Nat.le_of_lt k.isLt⟩
  obtain ⟨d,small,seen,largest⟩ := top j lt
  have du := up d seen
  refine ⟨d,_,small,(clear _ lt).1,(clear _ lt).2,?_,?_⟩
  · intro k gt hit
    exact (Nat.not_le_of_gt gt) (largest k hit)
  intro i hi
  obtain ⟨v,vm,hit,bound⟩ := top i hi
  have uv := min v.val ⟨i,hi,bound⟩
  exact ⟨v,by omega,vm,hit⟩

theorem clip_upper {q : Nat} (prev : TowerClip (q+1) g C)
    (hr : r ≤ n) (P L : Fin (q+2)) (xs : List (Move n (q+2)))
    {c : Board n (q+2)} (base : ∀ j, r ≤ j.val → c j = P)
    (leg : LegalPath c xs) (live : ∀ i, r ≤ i.val → Visits xs i)
    (off : Avoids L (high r c xs)) :
    (q = 1 → n-r ≤ 1) ∧ ∃ V, Plays (n-r) V ∧ V.Sublist (high r c xs) ∧
      4*V.length + g (n-r) ≤ 4*(high r c xs).length + C := by
  obtain ⟨h,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  rw [Nat.add_sub_cancel_left]
  obtain ⟨ys,ly,eq,hit⟩ := projectUpper r (m := h) _ _ leg
  have same : upper (r := r) c = fun _ => P := funext (fun j => base _ (by simp))
  rw [same] at ly eq
  have tower : Tower h P (high r c xs) :=
    ⟨ys,ly,fun i => hit i (live _ (by simp)),by rw [← eq]; exact .refl _⟩
  obtain ⟨V,tower',sub⟩ := tower.shrink off
  refine ⟨?_,?_⟩
  · intro hq
    subst q
    obtain ⟨as,la,all,sub⟩ := tower'
    exact two_size (W := word (fun _ => omitPeg L P) as) ⟨_,as,la,all,rfl⟩
  obtain ⟨Z,play,inc,gain⟩ := prev tower'
  have size := sub.length_le
  rw [List.length_map] at size
  exact ⟨_,play.map _ (fun _ _ => lift_inj L),(inc.map _).trans sub,by rw [List.length_map]; omega⟩

private theorem start_low {i : Nat} (P : Fin (i+3)) (d : Fin n)
    (xs : List (Move n (i+3))) (leg : LegalPath (fun _ => P) xs)
    (seen : Visits xs d) :
    ∃ as bs, xs = as ++ bs ∧ distance i (d.val+1) ≤ 2*as.length + 1 ∧
      high (d.val+1) (fun _ => P) as = [] ∧ ¬Visits as d ∧ Visits bs d := by
  obtain ⟨as,D,bs,rfl,idle⟩ := first_disk_move d xs seen
  have la := ((legalPath_append ..).mp leg).1
  have cut : LegalPath (fun _ => P) (as ++ [(d,D)]) :=
    ((legalPath_append _ (as ++ [(d,D)]) bs).mp (by simpa using leg)).1
  let f : Fin (d.val+1) → Fin n := Fin.castLE d.isLt
  have vis : Visits ([] ++ (as ++ [(d,D)])) (f (Fin.last d.val)) :=
    ⟨(d,D),by simp,rfl⟩
  have cost := tower_at_visit f (fun _ _ lt => lt) _ [] (as ++ [(d,D)]) cut vis P
    (Reach.refl _) (tower_lower i _)
  simp only [List.length_nil,List.length_append,List.length_cons] at cost
  have fix : ¬Visits as d := fun ⟨a,h,e⟩ => idle a h e
  refine ⟨as,(d,D)::bs,rfl,by omega,?_,fix,⟨_,List.mem_cons_self,rfl⟩⟩
  exact high_idle _ _ _ (fun i hi => (barrier d i hi _ _ la fix).1 rfl)

theorem clip_join {a b : Nat} (c : Board n p) (as bs : List (Move n p))
    (leg : LegalPath c (as++bs)) (hr : r ≤ n)
    (lo : Covers r bs) (saved : b ≤ 2*as.length+1)
    (empty : high r c as = [])
    {V : Word p} (play : Plays (n-r) V)
    (sub : V.Sublist (high r c (as++bs)))
    (cost : 4*V.length + g (n-r) ≤ 4*(high r c (as++bs)).length + C)
    (split : a ≤ 2*b + g (n-r)) :
    ∃ W, Plays n W ∧ W.Sublist (word c (as++bs)) ∧
      4*W.length + a ≤ 4*(word c (as++bs)).length + (C+2) := by
  rw [high_append,empty,List.nil_append] at sub cost
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  rw [Nat.add_sub_cancel_left] at play cost split
  obtain ⟨W,h,inc,len⟩ := reinsert r _ _ ((legalPath_append ..).mp leg).2 lo sub play
  refine ⟨W,h,?_,?_⟩
  · rw [word_append]; exact inc.trans (List.sublist_append_right ..)
  rw [length_word,List.length_append]
  omega

private theorem clip_departure {i : Nat} (prev : TowerClip (i+2) g C)
    (split : ∀ r k, 0 < k → (i=0 → k≤1) →
      distance i (r+k) ≤ 2*distance i r + g k)
    (P X : Fin (i+3)) (m : Fin n) (last : m.val+1=n) (pos : 0<m.val)
    (xs : List (Move n (i+3))) (leg : LegalPath (fun _ => P) (xs++[(m,X)]))
    (idle : ¬Visits xs m) :
    ∃ V, Plays n V ∧ V.Sublist (word (fun _ => P) (xs++[(m,X)])) ∧
      4*V.length + distance i n ≤ 4*(word (fun _ => P) (xs++[(m,X)])).length + (C+2) := by
  let c : Board n (i+3) := fun _ => P
  have ⟨lx,step⟩ := (legalPath_append c xs [(m,X)]).mp leg
  have old : run c xs m=P := run_stationary c m xs (fun a h e => idle ⟨a,h,e⟩)
  have clear (j) (lt : j < m) : run c xs j ≠ P ∧ run c xs j ≠ X := by
    rw [← old]; exact step.1.2 j lt
  have moved (j) (lt : j < m) : Visits xs j := by
    apply Classical.byContradiction
    intro no
    exact (clear j lt).1 (run_stationary _ j xs (fun a h e => no ⟨a,h,e⟩))
  have live (j) : Visits (xs++[(m,X)]) j := by
    rw [visits_append]
    by_cases eq : j = m
    · exact .inr ⟨_,List.mem_cons_self,eq.symm⟩
    exact .inl (moved j (by omega))
  obtain ⟨d,L,small,lp,ll,off,hit⟩ := visitor_cut c P X m xs rfl last pos idle clear
  have safe : Avoids L (high (d.val+1) c (xs++[(m,X)])) := by
    rw [high_append]
    apply Avoids.append (avoid_high off)
    simp only [high,old,ite_eq_right (show ¬m.val < d.val+1 by omega)]
    exact Avoids.single lp.symm ll.symm
  obtain ⟨tiny,V,play,inc,cost⟩ := clip_upper (q := i+1) prev (show d.val+1 ≤ n from d.isLt) P L _ (c := c) (fun _ _ => rfl) leg (fun j _ => live j) safe
  obtain ⟨as,bs,rfl,saved,empty,fixed,active⟩ := start_low P d _ lx (moved d small)
  have hi (k) (ge : d ≤ k) : ¬Visits as k := by
    by_cases e : k=d
    · exact e.symm ▸ fixed
    exact (barrier d k (by omega) c as ((legalPath_append ..).mp lx).1 fixed).1 rfl
  have lo : Covers (d.val+1) (bs++[(m,X)]) := by
    intro i low
    rw [visits_append]
    left
    by_cases eq : i=d
    · exact eq.symm ▸ active
    obtain ⟨k,ge,km,on⟩ := hit i (by omega)
    have seen := on.split.resolve_left (fun early => (clear i (by omega)).1
      (early.start_of_idle (hi k ge)).symm)
    have v := ((visits_append ..).mp (moved k km)).resolve_left (hi k ge)
    apply seen.activation ((legalPath_append ..).mp lx).2 (show i < k by omega) v
    rw [run_append]
  rw [List.append_assoc] at leg inc cost ⊢
  exact clip_join c _ _ leg (show d.val+1 ≤ n from d.isLt) lo saved empty play inc cost (by
    have h := split (d.val+1) (n-(d.val+1)) (by omega) (fun e => tiny (by omega))
    rwa [Nat.add_sub_of_le (show d.val+1 ≤ n from d.isLt)] at h)

theorem TowerClip.step {i : Nat} (prev : TowerClip (i+2) g C)
    (split : ∀ r k, 0 < k → (i=0 → k≤1) →
      distance i (r+k) ≤ 2*distance i r + g k) :
    TowerClip (i+3) (distance i) (C+2) := by
  intro n P W tower
  obtain ⟨xs,lx,all,sub⟩ := tower
  by_cases small : n ≤ 1
  · have plan := (distance_spec i (start i 0+n)).2 _ (cell_plan i 0 n (by
      cases i <;> simpa [width] using small)).transfer
    have price : distance i n ≤ n := by cases i <;> simpa [start,cost,base] using plan
    exact ⟨_,⟨_,xs,lx,all,rfl⟩,sub,by have := sub.length_le; omega⟩
  let m : Fin n := ⟨n-1,by omega⟩
  obtain ⟨us,X,vs,rfl,idle⟩ := first_disk_move m xs (all m)
  rw [List.append_cons] at lx sub
  rw [word_append] at sub
  have front := (List.sublist_append_left ..).trans sub
  obtain ⟨V,h,i,len⟩ := clip_departure prev split P X m (by simp [m]; omega)
    (by simp [m]; omega) us ((legalPath_append ..).mp lx).1
    (fun ⟨a,mv,e⟩ => idle _ mv e)
  exact ⟨V,h,i.trans front,by have := front.length_le; omega⟩

/-- A half-transfer through the first departure of the bottom disk. -/
theorem tower_word_at_distance (i n : Nat) :
    ∃ (P : Fin (i+3)) (W : Word (i+3)), Tower n P W ∧ 2*W.length ≤ distance i n + 1 := by
  cases n with
  | zero =>
    let P : Fin (i+3) := ⟨0,by omega⟩
    exact ⟨P,[],⟨[],trivial,fun d => Fin.elim0 d,.refl _⟩,Nat.zero_le _⟩
  | succ n =>
    obtain ⟨P,Q,xs,ne,ev,len⟩ := evacuation_at_distance i n
    obtain ⟨l,w,_⟩ := appendBase ev.legal ne ev.evacuated
    have eq : withBase (n := n) (fun _ => P) P = fun _ => P := by
      funext j
      induction j using Fin.lastCases with
      | last => simp [withBase]
      | cast j => simp [withBase]
    rw [eq] at l w
    refine ⟨P,_,⟨_,l,?_,.refl _⟩,by rw [w,List.length_append,length_word]; simp; omega⟩
    intro j
    rw [visits_append]
    induction j using Fin.lastCases with
    | last => exact .inr ⟨_,List.mem_cons_self,rfl⟩
    | cast j =>
      left
      apply (liftPath P ev.legal).2.2.2.2 j
      apply Classical.byContradiction
      intro fixed
      exact (ev.evacuated j).1 (run_stationary _ _ xs (fun a ha e => fixed ⟨a,ha,e⟩))

/-- The full price in terms of the true distance. There is no
Frame–Stewart or Grosu assumption at any smaller size or peg count. -/
theorem tower_clip (i : Nat) : TowerClip (i+3) (distance i) (2*i+3) := by
  induction i with
  | zero =>
    have base : TowerClip 2 (fun _ => 1) 1 := by
      intro n P W t
      obtain ⟨xs,h,v,sub⟩ := t
      exact ⟨_,⟨_,xs,h,v,rfl⟩,sub,by dsimp; have := sub.length_le; omega⟩
    intro n P W t
    refine TowerClip.step (i := 0) base ?_ t
    intro r k pos one
    have eq : k=1 := by have := one rfl; omega
    subst k
    have up := (distance_spec 0 (r+1)).2 _ (three_transfer _)
    obtain ⟨xs,legal,last,cost⟩ := (distance_spec 0 r).1 0 1
    have lo := three_tower r 0 1 (by decide) xs legal last
    rw [Nat.pow_succ] at up
    have := Nat.two_pow_pos r
    omega
  | succ i ih =>
    rw [show 2*(i+1)+3=2*i+3+2 by omega]
    intro n P W t
    refine TowerClip.step (i := i+1) (g := distance i) ih ?_ t
    intro r k _ _
    exact (distance_spec (i+1) (r+k)).2 _
      (split_transfer (p := i+3) (by omega) (distance_spec (i+1) r).1 (distance_spec i k).1)

/-- Four times the essential distance is at most H_p(n)+2p-1. -/
theorem same_size (i : Nat) {G : Nat} (g : EssentialLowerBound n (i+3) G) :
    4*G+1 ≤ distance i n + 2*(i+3) := by
  obtain ⟨P,W,tower,half⟩ := tower_word_at_distance i n
  obtain ⟨V,⟨c,xs,leg,all,rfl⟩,_,pay⟩ := tower_clip i tower
  have lower := g c xs leg all
  rw [length_word] at pay
  omega

theorem same_cell (i l e G : Nat) (room : e ≤ width i l)
    (low : EssentialLowerBound (start i l+e) (i+3) G)
    (sharp : cost i l e+2*(i+3) ≤ 4*G+1) :
    distance i (start i l+e) = cost i l e := by
  have upper := (distance_spec _ _).2 _ (cell_plan i l e room).transfer
  have lower := same_size i low
  omega

end Hanoi.Replay

end ModHanoiTowerClip

section ModHanoiAllPegWitness

/-! Supporting lines, local replay lemmas, and consequences of weight doubling.
The exponent is the first argument of cap. HanoiIntervalUpgrade proves
the doubling step. HanoiAllExact applies it to both minima. -/
namespace Hanoi.Replay.AllPegWitness
open Essential Propagation General Gates

def cap : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | t+1, a+1 => cap (t+1) a + 2*cap t (a+1) + a

@[simp] theorem one (t : Nat) : cap t 1 = 0 := by
  induction t with
  | zero => simp [cap]
  | succ t ih => rw [cap,cap,ih]

theorem two (t : Nat) : cap t 2 + 1 = 2^t := by
  induction t with
  | zero => simp [cap]
  | succ t ih =>
    rw [cap,one,Nat.pow_succ]
    change 0 + 2*cap t 2 + 1 + 1 = _
    omega

theorem second (t a : Nat) :
    cap (t+1) (a+2) + cap (t+1) a + 2*cap t (a+1) =
    2*cap (t+1) (a+1) + 2*cap t (a+2) + 1 := by
  rw [cap,cap]
  rw [show a+1+1 = a+2 by rfl]
  omega

theorem agree (i t : Nat) : cap (t+1) (i+3) = General.K i t := by
  induction i generalizing t with
  | zero =>
    induction t with
    | zero => simp [cap,General.K,threeDeficit]
    | succ t ih =>
      have eq := two (t+1+1)
      rw [Nat.pow_succ 2 (t+1)] at eq
      rw [cap,ih,General.K,General.K,threeDeficit]
      change cap (t+1+1) 2 + 2*threeDeficit t + 2 = _
      omega
  | succ i lower =>
    induction t with
    | zero =>
      rw [cap,lower,seed,seed,show i+1+2 = i+2+1 by rfl,IntervalBound.tri_succ (i+2)]
      simp only [cap]
      omega
    | succ t ih =>
      rw [cap,lower,ih,General.K]; omega

variable {p n m a t : Nat}

private theorem active_path {n p f : Nat} (path : ChangingPath n p f) (hole : Fin p) :
    ∃ (c : Board n p) (xs : List (Move n p)), LegalPath c xs ∧ (∀ i, Visits xs i) ∧
      xs.length ≤ f := by
  obtain ⟨c,d,_,moved,ms,legal,last,cost⟩ := path hole
  refine ⟨c,ms,legal,?_,cost⟩
  intro i
  by_cases h : Visits ms i
  · exact h
  · have idle := run_stationary c i ms (fun m hm eq => h ⟨m,hm,eq⟩)
    rw [last] at idle
    exact False.elim (moved i idle.symm)

/-- Lemma 2 in the direction needed for discarding a witness. No optimality input. -/
theorem supply (t a : Nat) :
    ∃ (n : Nat) (c : Board n a) (xs : List (Move n a)), LegalPath c xs ∧ (∀ i, Visits xs i) ∧
      xs.length + cap t a ≤ 2^t*n := by
  by_cases easy : cap t a = 0
  · exact ⟨0,fun i => Fin.elim0 i,[],trivial,fun i => Fin.elim0 i,by simp [easy]⟩
  cases t with
  | zero => exact False.elim (easy (by simp [cap]))
  | succ t =>
    match a with
    | 0 => exact False.elim (easy (by simp [cap]))
    | 1 => exact False.elim (easy (one _))
    | 2 =>
      refine ⟨1,fun _ => 0,[(0,1)],⟨⟨by decide,fun i h => by omega⟩,trivial⟩,
        fun i => ⟨_,List.mem_cons_self,by omega⟩,?_⟩
      simp only [List.length_cons,List.length_nil,Nat.mul_one]
      have := two (t+1)
      omega
    | i+3 =>
      obtain ⟨f,path,up⟩ := essential_frame_upper i (t+1) 0 (Nat.zero_le _)
      obtain ⟨c,xs,leg,all,lo⟩ := active_path path ⟨0, by omega⟩
      refine ⟨_,c,xs,leg,all,?_⟩
      have eq := exact_constant i t
      rw [scale] at eq
      simp only [cost, Nat.mul_zero, Nat.add_zero] at up
      rw [agree]
      change xs.length + General.K i t ≤ 2^(t+1)*start i (t+3)
      change 4*f+1 ≤ base i (t+3)+2*(i+3) at up
      omega

variable {c : Board n p} {d : Board m p} {xs : List (Move n p)} {ys : List (Move m p)}
  {D : Mask p} {R W U V : Request p}

/-- Deleting observations preserves every witness move, even those after the last request. -/
theorem thin (rd : Reads c xs R V) (sub : U.Sublist R) : ∃ Z, Reads c xs U Z := by
  induction rd generalizing U with
  | done => cases sub; exact ⟨_,.done _⟩
  | move leg _ ih =>
    obtain ⟨_,hz⟩ := ih sub
    exact ⟨_,.move leg hz⟩
  | see free _ ih =>
    cases sub with
    | cons _ h => exact ih h
    | cons_cons _ h =>
      obtain ⟨_,hz⟩ := ih h
      exact ⟨_,.see free hz⟩

def StartsOff (D : Mask p) (c : Board n p) := ∀ i, ¬ D (c i)

/-- Section 4: the new witness still starts off the shared pegs, reads
the retained real requests, and activates all disks of both layers. -/
theorem fold_witness (saved : Reads c xs R V) (sub : U.Sublist R)
    (live : Reads d ys W U) (s₁ : StartsOff D c) (s₂ : StartsOff D d)
    (all₁ : ∀ i, Visits xs i) (all₂ : ∀ i, Visits ys i) :
    ∃ zs Z, Reads (stack c d) zs W Z ∧ StartsOff D (stack c d) ∧
       (∀ i, Visits zs i) ∧ zs.length = xs.length + ys.length := by
  obtain ⟨_,lo⟩ := thin saved sub
  obtain ⟨z,rd,⟨len,l,r⟩,_⟩ := Gates.merge lo live
  refine ⟨z,_,rd,?_,?_,len⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using s₁ i
    | right i => simpa using s₂ i
  · intro i
    induction i using Fin.addCases with
    | left i => exact (l i).mpr (all₁ i)
    | right i => exact (r i).mpr (all₂ i)

/-- Equation (9), with the negative adjustment moved across the inequality. -/
theorem fold_bound (old : Support p (2^t) (cap t p))
    (saved : Reads c xs R V) (sub : U.Sublist R) (live : Reads d ys W U)
    (all₁ : ∀ i, Visits xs i) (all₂ : ∀ i, Visits ys i) :
    2^t*n + 2^t*m ≤ xs.length + ys.length + cap t p := by
  obtain ⟨zs,_,rd,_,all,len⟩ := fold_witness (D := fun _ => False) saved sub live
    (fun _ => id) (fun _ => id) all₁ all₂
  have h := old _ _ rd.legal all
  rwa [Nat.mul_add,len] at h

/-- The idle witness disks can clear the entire initial large path on the omitted pegs. -/
private theorem prepend_reads (f : Fin a → Fin p) (inj : ∀ i j, f i = f j → i = j)
    (off : ∀ i j, c i ≠ f j) (leg : LegalPath c xs)
    {b : Board m a} {us : List (Move m a)} (hi : LegalPath b us) :
    ∃ vs A B, Reads (f ∘ b) vs [] A ∧ Reads c xs A B ∧
      vs.length = us.length ∧ (∀ i, Visits us i → Visits vs i) := by
  induction us generalizing b with
  | nil =>
    obtain ⟨_,rd⟩ := (no_requests _ _).mpr leg
    exact ⟨[],[],_,.done _,rd,rfl,fun _ h => by simp [Visits] at h⟩
  | cons u us ih =>
    obtain ⟨i,y⟩ := u
    obtain ⟨vs,A,B,r,s,len,hit⟩ := ih hi.2
    have eq : f ∘ place b i y = place (f ∘ b) i (f y) := by
      funext j; by_cases h : j=i <;> simp [place,h]
    rw [eq] at r
    have ok : Legal (f ∘ b) (i,f y) := by
      refine ⟨fun h => hi.1.1 (inj _ _ h),?_⟩
      intro j lt
      have h := hi.1.2 j lt
      exact ⟨fun e => h.1 (inj _ _ e),fun e => h.2 (inj _ _ e)⟩
    refine ⟨_,_,_,.move ok r,.see ?_ s,by simp [len],?_⟩
    · intro j e
      exact e.elim (off j _) (off j _)
    · intro j h
      rw [visits_cons] at h ⊢
      exact h.imp id (hit j)

/-- Equation (10). The omitted pegs can support an independent earlier
path. Only the previous weight on the full local board enters the bound. -/
theorem discard (old : Support p (2^t) (cap t p))
    (f : Fin a → Fin p) (inj : ∀ i j, f i = f j → i = j)
    (off : ∀ i j, c i ≠ f j) (leg : LegalPath c xs) (all : ∀ i, Visits xs i) :
    2^t*n + cap t a ≤ xs.length + cap t p := by
  obtain ⟨_,b,us,ok,act,pay⟩ := supply t a
  obtain ⟨vs,A,B,r,s,len,hit⟩ := prepend_reads f inj off leg ok
  have h := fold_bound old s (.refl A) r all (fun i => hit i (act i))
  omega

/-- Equation (13). L and R are the v-weighted counts, l and r are the
selected lengths. B and D can be negative. The outer intersections cancel. -/
theorem split_balance (t a : Nat) (L R l r c B D : Int)
    (overlap : l+r ≤ c+1) :
    L+R-c+B+D-cap (t+1) (a+2) ≤
      (B+L-l-cap t (a+2)+cap t (a+1)) + (D+R-r-cap t (a+2)+cap t (a+1))
        - 2*(cap (t+1) (a+1) : Int) + cap (t+1) a := by
  have h := second t a
  omega

theorem leaf (t a : Nat) (L R l r c B D : Int)
    (left : B+L-l ≤ cap t (a+2)) (right : D+R-r ≤ cap t (a+2))
    (overlap : l+r ≤ c+1) :
    L+R-c+B+D + cap (t+1) (a+1) ≤ cap (t+1) (a+2) := by
  have h : cap (t+1) (a+2) = cap (t+1) (a+1) + 2*cap t (a+2) + (a+1) := by
    rw [cap]
  omega

/-- The induction step on the exponent, proved in HanoiIntervalUpgrade. -/
def Upgrade : Prop :=
  ∀ t, (∀ a, Support a (2^t) (cap t a)) → ∀ a, Support a (2^(t+1)) (cap (t+1) a)

theorem lines (hyp : Upgrade) (t a : Nat) : Support a (2^t) (cap t a) := by
  induction t generalizing a with
  | zero =>
    intro n c xs leg all
    simpa [cap] using Grosu.disk_count n a c xs leg all
  | succ t ih => exact hyp t ih a

theorem cell_bound (hyp : Upgrade) (i t e : Nat) :
    EssentialLowerBound (start i (t+3)+e) (i+3) ((cost i (t+3) e+2*i+8)/4) := by
  intro c xs leg all
  have h := lines hyp (t+1) (i+3) c xs leg all
  rw [agree,Nat.mul_add] at h
  have he := exact_constant i t
  rw [scale] at he
  rw [cost,scale]
  omega

theorem tower (hyp : Upgrade) (i n : Nat) :
    Plan i n (distance i n) ∧ (∀ f, Plan i n f → distance i n ≤ f) ∧
      TowerLowerBound n (i+3) (distance i n) := by
  refine ⟨?_,fun _ plan => (distance_spec ..).2 _ plan.transfer,tower_lower _ _⟩
  by_cases low : n ≤ IntervalBound.tri (i+2)
  · obtain ⟨l,e,rfl,room,eq⟩ := optimal_through_pairs i n low
    rw [eq]
    exact cell_plan i l e room
  have ⟨_,_,_,_,size,_⟩ := early_levels i
  have next : start i 3 = start i 2 + width i 2 := next_start i 2
  obtain ⟨t,e,rfl,lt⟩ := cell_exists i n (by omega)
  have room := Nat.le_of_lt lt
  have eq := tower_of_sharp_essential i (t+1) e _ room (cell_bound hyp i t e)
    (by rw [show t+1+2=t+3 by omega]; omega)
  rw [eq]
  exact cell_plan _ _ _ room

private theorem small (m p : Nat) (room : m < p) : ChangingPath m p m := by
  induction m generalizing p with
  | zero =>
    intro hole
    let c : Board 0 p := fun i => Fin.elim0 i
    exact ⟨c,c,fun i => Fin.elim0 i,fun i => Fin.elim0 i,Reach.refl _⟩
  | succ m ih =>
    cases p with
    | zero => omega
    | succ p =>
      let P : Fin (p+1) := ⟨0,by omega⟩
      let Q : Fin (p+1) := ⟨1,by omega⟩
      have ev : EvacuationLength 0 P Q 0 := ⟨[],trivial,fun i => Fin.elim0 i,rfl⟩
      simpa [Nat.one_add] using changing_extend (ih p (by omega)) (by simp [P,Q]) ev

theorem gamma (hyp : Upgrade) (i n : Nat) :
    ∃ f, (if n < i+2 then f=n else 4*f = distance i n + 2*i+5) ∧
      (∃ (c : Board n (i+3)) (xs : List (Move n (i+3))),
        LegalPath c xs ∧ (∀ j, Visits xs j) ∧ xs.length = f) ∧
      EssentialLowerBound n (i+3) f := by
  suffices ∃ f, (if n < i+2 then f=n else 4*f = distance i n + 2*i+5) ∧
      ChangingPath n (i+3) f ∧ EssentialLowerBound n (i+3) f by
    obtain ⟨f,eq,path,lo⟩ := this
    obtain ⟨c,xs,leg,all,len⟩ := active_path path ⟨0,by omega⟩
    exact ⟨f,eq,⟨c,xs,leg,all,Nat.le_antisymm len (lo c xs leg all)⟩,lo⟩
  split
  next h => exact ⟨_,rfl,small _ _ (by omega),Grosu.disk_count n _⟩
  next h =>
    obtain ⟨_,_,s,b,_,_⟩ := early_levels i
    obtain ⟨t,e,rfl,lt⟩ := cell_exists i n (by omega)
    have room := Nat.le_of_lt lt
    cases t with
    | zero =>
      obtain ⟨low,path⟩ := essential_level_two i e room
      have val : cost i 2 e + 2*i+5 = 4*(start i 2+e) := by
        rw [cost,b,s,show (2:Nat)^2=4 by decide]; omega
      have eq := same_cell i 2 e _ room low (by omega)
      exact ⟨_,by rw [eq]; exact val.symm,path,low⟩
    | succ t =>
      obtain ⟨f,path,up⟩ := essential_frame_upper i (t+1) e room
      have lo := cell_bound hyp i t e
      have := path.lower_le ⟨0,by omega⟩ lo
      change 4*f+1 ≤ cost i (t+3) e+2*(i+3) at up
      have eq : f = (cost i (t+3) e+2*i+8)/4 := by omega
      have dist := same_cell i (t+3) e _ room lo (by omega)
      exact ⟨f,by rw [dist]; omega,path,eq.symm ▸ lo⟩


end Hanoi.Replay.AllPegWitness

namespace Hanoi.Replay.AllPegWitness.Prepared
open Essential Gates

variable {p a t n : Nat} {D E S : Mask p} {A R W U V : Request p} {b : Int}
  {c : Board n p} {xs : List (Move n p)}

def Within (D : Mask p) (A : Request p) : Prop :=
  ∀ M ∈ A, ∀ x, M x → D x

/-- Any preliminary moves on D are allowed but included in the length.
The fee b can be negative. The extremal formulation does not need a maximum. -/
def Limit (t : Nat) (D : Mask p) (W : Request p) (b : Int) : Prop :=
  ∀ (A : Request p), Within D A → ∀ (U : Request p), U.Sublist (A ++ W) →
    ∀ n l, Emits n [] U l → ((2^t*n : Nat) : Int) ≤ l + b

theorem weaken (old : Limit t D R b) (sub : W.Sublist R) : Limit t D W b :=
  fun A ok U inc => old A ok U (inc.trans (sub.append_left A))

/-- Old private pegs are disjoint from the absorbed segment. -/
theorem absorb (old : Limit t D W b) (smaller : ∀ x, E x → D x)
    (prep : Within D R) : Limit t E (R ++ W) b := by
  intro A ok U inc
  rw [← List.append_assoc] at inc
  refine old (A++R) ?_ U inc
  intro M h x hx
  rcases List.mem_append.mp h with l | r
  · exact smaller _ (ok M l x hx)
  · exact prep M r x hx

theorem wait_on (rr : Reads c xs W V) (start : StartsOff D c)
    (ok : Within D A) : Reads c xs (A++W) (A++V) := by
  induction A with
  | nil => exact rr
  | cons M A ih =>
    refine .see (fun i h => start i (ok M List.mem_cons_self _ h)) ?_
    exact ih (fun N mem => ok N (List.mem_cons_of_mem M mem))

/-- Subselect real observations while keeping every recorded move in order. -/
theorem select_reads (rd : Reads c xs R V) (sub : U.Sublist R) :
    ∃ Z, Reads c xs U Z ∧ Z.Sublist V := by
  induction rd generalizing U with
  | done => cases sub; exact ⟨_,.done _,.refl _⟩
  | move leg _ ih =>
    obtain ⟨_,hz,inc⟩ := ih sub
    exact ⟨_,.move leg hz,inc.cons_cons _⟩
  | see free _ ih =>
    cases sub with
    | cons _ h =>
      obtain ⟨_,hz,inc⟩ := ih h
      exact ⟨_,hz,inc.cons _⟩
    | cons_cons _ h =>
      obtain ⟨_,hz,inc⟩ := ih h
      exact ⟨_,.see free hz,inc.cons_cons _⟩

/-- Put the recorded disks BELOW the replay in size order. The initial segment on
the shared pegs is untouched, and no larger auxiliary board is introduced. -/
theorem split_limit (old : Limit t D R b)
    (rd : Reads c xs W V) (sub : V.Sublist R) (start : StartsOff D c)
    (all : ∀ i, Visits xs i) :
    Limit t D W (b - ((2^t*n : Nat) : Int) + xs.length) := by
  intro A ok U inc m l replay
  obtain ⟨d,ys,hi,hits,rfl⟩ := replay
  obtain ⟨Z,lo,keep⟩ := select_reads (wait_on rd start ok) inc
  obtain ⟨zs,merged,⟨len,left,right⟩,_⟩ := Gates.merge lo hi
  have active : ∀ i, Visits zs i := by
    intro i
    induction i using Fin.addCases with
    | left i => exact (left i).mpr (all i)
    | right i => exact (right i).mpr (hits i)
  have h := old A ok Z (keep.trans (sub.append_left A)) (n+m) zs.length
    ⟨_,_,merged,active,rfl⟩
  rw [Nat.mul_add,len] at h
  omega

/-- The recorded initial segment alone also bounds the terminal contribution. -/
theorem terminal (old : Limit t D R b) (rd : Reads c xs [] V)
    (sub : V.Sublist R) (all : ∀ i, Visits xs i) :
    ((2^t*n : Nat) : Int) ≤ xs.length + b :=
  old [] (by simp [Within]) V sub n _ ⟨_,xs,rd,all,rfl⟩

private theorem within_iff (rd : Reads c xs [] V) :
    Within S V ↔ ∀ e ∈ word c xs, S e.1 ∧ S e.2 := by
  induction xs generalizing c V with
  | nil => cases rd; simp [Within,word]
  | cons z xs ih =>
    obtain ⟨i,y⟩ := z
    cases rd with
    | move leg tail =>
      have step : (S (edge (c i) y).1 ∧ S (edge (c i) y).2) ↔ (S (c i) ∧ S y) := by
        unfold edge; split <;> simp [and_comm]
      rw [word,List.forall_mem_cons,step,← ih tail]
      unfold Within
      rw [List.forall_mem_cons]
      simp [ends,or_imp,forall_and]

/-- Equip a new side with zero correction. f numbers S by local pegs. -/
theorem initial_limit (old : Support a (2^t) (cap t a))
    (f : Fin p → Fin a) (inj : ∀ x y, S x → S y → f x = f y → x = y)
    (inc : ∀ x, D x → S x) (rangeW : Within S W) :
    Limit t D W (cap t a) := by
  intro A ok U sub n l replay
  obtain ⟨c,xs,rd,all,rfl⟩ := replay
  have inS : Within S U := by
    intro M h x hx
    rcases List.mem_append.mp (sub.subset h) with m | m
    · exact inc _ (ok M m x hx)
    · exact rangeW M m x hx
  have edges := (within_iff rd).mp inS
  have away : ∀ P, ¬S P → Avoids P (word c xs) := by
    intro P out e m
    obtain ⟨u,v⟩ := edges e m
    exact ⟨fun eq => out (eq ▸ u),fun eq => out (eq ▸ v)⟩
  have initS : ∀ i, S (c i) :=
    fun i => Classical.byContradiction fun h => (away _ h).start (all i) rfl
  have destS : ∀ z ∈ xs, S z.2 :=
    fun z m => Classical.byContradiction fun h => (away _ h).dests z m rfl
  obtain ⟨ys,leg,_,letters,hit⟩ := relabel f S inj c xs rd.legal initS destS
  have h := old _ _ leg (fun i => hit _ (all i))
  have len := congrArg List.length letters
  simp only [length_word,List.length_map] at len
  omega

/-- A swallowed child has a nonpositive correction, as its entire
board is available for preliminary moves. -/
theorem absorbed (lim : Limit t D W b)
    (f : Fin a → Fin p) (inj : ∀ i j, f i = f j → i = j)
    (inside : ∀ i, D (f i)) : (cap t a : Int) ≤ b := by
  obtain ⟨n,c,xs,leg,all,pay⟩ := supply t a
  obtain ⟨ys,ok,_,letters,hit⟩ := relabel f (fun _ => True) (fun i j _ _ => inj i j)
    c xs leg (fun _ => trivial) (fun _ _ => trivial)
  obtain ⟨A,rd⟩ := (no_requests _ _).mpr ok
  have typed : Within D A := by
    rw [within_iff rd,letters]
    intro e he
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
    unfold renameEdge edge
    split <;> exact ⟨inside _,inside _⟩
  have h := lim A typed A (List.sublist_append_left ..) n ys.length
    ⟨_,ys,rd,fun i => hit i (all i),rfl⟩
  have len := congrArg List.length letters
  simp only [length_word,List.length_map] at len
  omega

/-- General constants in the two-interval application, including p=3. -/
theorem pair_constant (t a : Nat) :
    2*cap (t+1) (a+2) = cap (t+1) (a+1) + 2*cap t (a+2)
      + (cap (t+1) (a+2) + (a+1)) := by
  have h : cap (t+1) (a+2) = cap (t+1) (a+1) + 2*cap t (a+2) + (a+1) := by
    rw [cap]
  omega

/-- The two different constants in the seven-peg application. -/
theorem seven_values :
    2*cap 3 6 = cap 3 5 + 2*cap 2 6 + 370 ∧
    cap 3 7 + cap 3 5 = 2*cap 3 6 + 97 := by
  simp [cap]

end Hanoi.Replay.AllPegWitness.Prepared

end ModHanoiAllPegWitness
