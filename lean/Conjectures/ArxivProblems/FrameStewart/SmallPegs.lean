import Conjectures.ArxivProblems.FrameStewart.Base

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

section ModHanoiFourPeg

/-! Construct the four-peg costs used at the two joins of the tracking proof.
The Frame–Stewart value is the least cost of a split plan. Optimality of this
algorithm among *all* paths is not needed for these upper bounds. -/
namespace Hanoi

variable {j k p : Nat}

private def lowPart (c : Board (j+k) p) : Board j p := fun i => c ⟨i.val, by omega⟩
private def highPart (c : Board (j+k) p) : Board k p := fun i => c ⟨j+i.val, by omega⟩

private theorem split_board (c : Board (j+k) p) : joinRanks (lowPart c) (highPart c) = c := by
  funext i
  simp only [joinRanks, lowPart, highPart]; split
  · rfl
  · congr 1; apply Fin.ext; simp only; omega

private theorem uniform (a : Fin p) :
    joinRanks (j := j) (k := k) (fun _ => a) (fun _ => a) = fun _ => a := by
  funext i; simp [joinRanks]

private def includePeg (P : Fin (p+1)) (a : Fin p) : Fin (p+1) :=
  if a.val < P.val then ⟨a.val, by omega⟩ else ⟨a.val+1, by omega⟩

private def removePeg (P a : Fin (p+1)) (ha : a ≠ P) : Fin p :=
  if h : a.val < P.val then ⟨a.val, by have := P.isLt; omega⟩ else ⟨a.val-1, by have := a.isLt; omega⟩

private theorem include_inj (P : Fin (p+1)) (a b : Fin p) (e : includePeg P a = includePeg P b) : a = b := by
  have v := congrArg Fin.val e
  unfold includePeg at v; split at v <;> split at v <;> simp only at v <;> omega

private theorem include_other (P : Fin (p+1)) (a : Fin p) : P ≠ includePeg P a := by
  intro e; have v := congrArg Fin.val e
  unfold includePeg at v; split at v <;> simp only at v <;> omega

private theorem include_remove (P a : Fin (p+1)) (h : a ≠ P) : includePeg P (removePeg P a h) = a := by
  apply Fin.ext
  by_cases ha : a.val < P.val
  · simp [includePeg, removePeg, ha]
  · have le : P.val ≤ a.val-1 := by omega
    simp [includePeg, removePeg, ha, show ¬a.val-1 < P.val by omega]; omega

/-- A legal path on the remaining p pegs lifts to the larger disks while
the whole small tower stays on the omitted peg. -/
private theorem under_parked {a b : Board k p} {l : Nat} (r : Reach a b l) (P : Fin (p+1)) :
    Reach (joinRanks (j := j) (fun _ => P) (includePeg P ∘ a))
      (joinRanks (fun _ => P) (includePeg P ∘ b)) l := by
  obtain ⟨ms, hl, rfl, count⟩ := r
  suffices path : Reach (joinRanks (j := j) (fun _ => P) (includePeg P ∘ a))
      (joinRanks (fun _ => P) (includePeg P ∘ run a ms)) ms.length from path.weaken count
  clear count
  induction ms generalizing a with
  | nil => exact Reach.refl _
  | cons m ms ih =>
    obtain ⟨d,dst⟩ := m
    let t : Fin (j+k) := ⟨j+d.val, by omega⟩
    let board := fun c : Board k p => joinRanks (j := j) (fun _ => P) (includePeg P ∘ c)
    have large : ¬j+d.val < j := by omega
    have sub : j+d.val-j = d.val := by omega
    have here : board a t = includePeg P (a d) := by simp [board, t, joinRanks, large, sub]
    have step : Legal (board a) (t,includePeg P dst) := by
      refine ⟨?_, ?_⟩
      · rw [show (t,includePeg P dst).1 = t from rfl, here]
        exact fun eq => hl.1.1 (include_inj _ _ _ eq)
      · intro i hi
        change i.val < j+d.val at hi
        change board a i ≠ board a t ∧ board a i ≠ includePeg P dst
        rw [here]
        by_cases lo : i.val < j
        · simpa [board, joinRanks, lo] using And.intro (include_other P (a d)) (include_other P dst)
        · let e : Fin k := ⟨i.val-j, by omega⟩
          have less : e < d := by change i.val-j < d.val; omega
          have ⟨u,v⟩ := hl.1.2 e less
          simpa [board, joinRanks, lo, e] using And.intro
            (fun eq => u (include_inj _ _ _ eq)) (fun eq => v (include_inj _ _ _ eq))
    have update : place (board a) t (includePeg P dst) = board (place a d dst) := by
      funext i
      by_cases lo : i.val < j
      · have ne : i ≠ t := by intro eq; have := congrArg Fin.val eq; dsimp [t] at this; omega
        simp [board, joinRanks, lo, place, ne]
      · by_cases eq : i = t
        · subst i; simp [board, joinRanks, t, place, large, sub]
        · have ne : i.val-j ≠ d.val := by
            intro same
            apply eq; apply Fin.ext; change i.val = j+d.val; omega
          simp [board, joinRanks, lo, place, Fin.ext_iff, ne, eq, t]
    obtain ⟨rest, legal, he, len⟩ := ih hl.2
    change LegalPath (board (place a d dst)) rest at legal
    change run (board (place a d dst)) rest = _ at he
    rw [← update] at legal he
    exact ⟨(t,includePeg P dst)::rest, ⟨step,legal⟩, he, Nat.succ_le_succ len⟩

private def threeCost : Nat → Nat
  | 0 => 0
  | n+1 => 2*threeCost n+1

private theorem threeCost_eq (n : Nat) : threeCost n = 2^n-1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [threeCost, ih, Nat.pow_succ]; have := Nat.two_pow_pos n; omega

theorem spare_peg {p : Nat} (hp : 3 ≤ p) (a b : Fin p) :
    ∃ s : Fin p, s ≠ a ∧ s ≠ b := by
  by_cases h0 : a.val ≠ 0 ∧ b.val ≠ 0
  · exact ⟨⟨0,by omega⟩, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega⟩
  by_cases h1 : a.val ≠ 1 ∧ b.val ≠ 1
  · exact ⟨⟨1,by omega⟩, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega⟩
  exact ⟨⟨2,by omega⟩, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega⟩

private theorem move_base {p n : Nat} (s old target : Fin (p+1))
    (so : s ≠ old) (st : s ≠ target) (different : old ≠ target) :
    Reach (joinRanks (j := n) (k := 1) (fun _ => s) (fun _ => old))
      (joinRanks (fun _ => s) (fun _ => target)) 1 := by
  let u := removePeg s old (Ne.symm so)
  let v := removePeg s target (Ne.symm st)
  have uv : u ≠ v := by
    intro eq
    have e := congrArg (includePeg s) eq
    exact different (by simpa [u,v,include_remove] using e)
  have one : Reach (n := 1) (fun _ => u) (fun _ => v) 1 := by
    refine ⟨[(0,v)], ⟨⟨uv, ?_⟩, True.intro⟩, ?_, Nat.le_refl _⟩
    · intro i hi; change i.val < 0 at hi; omega
    · funext i; have eq : i = 0 := by omega
      simp [run,place,eq]
  simpa only [Function.comp_def,u,v,include_remove] using under_parked (j := n) one s

/-- On three pegs an arbitrary board can be gathered onto any peg in 2^n-1 moves. -/
private theorem gather_three (n : Nat) (c : Board n 3) (target : Fin 3) :
    Reach c (fun _ => target) (threeCost n) := by
  induction n generalizing target with
  | zero =>
    have eq : c = fun _ => target := funext (fun i => Fin.elim0 i)
    rw [eq]; exact Reach.refl _
  | succ n ih =>
    let old := highPart (j := n) (k := 1) c 0
    have base : highPart (j := n) (k := 1) c = fun _ => old := by
      funext i; have eq : i = 0 := by omega
      rw [eq]
    by_cases same : old = target
    · have small := (ih (lowPart (k := 1) c) target).above_fixed (highPart (j := n) c)
      rw [split_board, base, same, uniform] at small
      exact small.weaken (by simp [threeCost]; omega)
    · obtain ⟨s, so, st⟩ := spare_peg (by decide) old target
      have s1 := (ih (lowPart (k := 1) c) s).above_fixed (highPart (j := n) c)
      rw [split_board, base] at s1
      have pivot := move_base (n := n) s old target so st same
      have s2 := (ih (fun _ => s) target).above_fixed (k := 1) (fun _ => target)
      rw [uniform] at s2
      exact ((s1.trans pivot).trans s2).weaken (by simp [threeCost]; omega)

theorem three_transfer (n : Nat) (a b : Fin 3) :
    Reach (n := n) (fun _ => a) (fun _ => b) (2^n-1) := by
  simpa only [threeCost_eq] using gather_three n (fun _ => a) b

/-- The Frame–Stewart splits for four pegs. The larger group is nonempty. -/
inductive FourSplitPlan : Nat → Nat → Prop where
  | empty : FourSplitPlan 0 0
  | split {u f : Nat} (v : Nat) (small : FourSplitPlan u f) :
      FourSplitPlan (u+(v+1)) (2*f + (2^(v+1)-1))

private theorem gather_around_park (c : Board k 4) (Q T : Fin 4)
    (outside : ∀ i, c i ≠ Q) (target : T ≠ Q) :
    Reach (joinRanks (j := j) (fun _ => Q) c) (joinRanks (fun _ => Q) (fun _ => T)) (2^k-1) := by
  let moved : Board k 3 := fun i => removePeg Q (c i) (outside i)
  have back : includePeg Q ∘ moved = c := by funext i; simp [moved, include_remove]
  have lifted := under_parked (j := j) (gather_three k moved (removePeg Q T target)) Q
  simpa [back, Function.comp_def, moved, include_remove, threeCost_eq] using lifted

theorem costs_of_four_plan {n f : Nat} (plan : FourSplitPlan n f) : FourPegCosts n f := by
  induction plan with
  | empty =>
    have unique (a b : Board 0 4) : a = b := funext (fun i => Fin.elim0 i)
    constructor
    · intro a b; rw [unique (fun _ : Fin 0 => a) (fun _ => b)]; exact Reach.refl _
    · intro c _ a; rw [unique c (fun _ => a)]; exact Reach.refl _
  | @split u f v _ ih =>
    let g := 2^(v+1)-1
    have transfer (a b : Fin 4) :
        Reach (n := u+(v+1)) (fun _ => a) (fun _ => b) (2*f+g) := by
      obtain ⟨Q,qa,qb⟩ := spare_peg (by decide) a b
      have first := (ih.transfer a Q).above_fixed (k := v+1) (fun _ => a)
      have middle := gather_around_park (j := u) (k := v+1) (fun _ => a) Q b (fun _ => Ne.symm qa) (Ne.symm qb)
      have last := (ih.transfer Q b).above_fixed (k := v+1) (fun _ => b)
      rw [uniform] at first last
      exact ((first.trans middle).trans last).weaken (by dsimp [g]; omega)
    refine ⟨transfer, ?_⟩
    intro c empty target
    obtain ⟨Q,unused⟩ := empty
    obtain ⟨alt,other,_⟩ := spare_peg (by decide) Q Q
    let T := if target = Q then alt else target
    have ht : T ≠ Q := by by_cases h : target = Q <;> simp [T, h, other]
    have lowEmpty : EmptyPeg (lowPart (j := u) (k := v+1) c) := ⟨Q, fun i => unused _⟩
    have small := (ih.gather _ lowEmpty Q).above_fixed (highPart c)
    rw [split_board] at small
    have middle := gather_around_park (j := u) (highPart (j := u) c) Q T (fun i => unused _) ht
    have last := (ih.transfer Q T).above_fixed (k := v+1) (fun _ => T)
    rw [uniform] at last
    exact (((small.trans middle).trans last).trans (transfer T target)).weaken (by dsimp [g]; omega)

theorem has_plan (n : Nat) : ∃ l, FourSplitPlan n l := by
  cases n with
  | zero => exact ⟨_, .empty⟩
  | succ n => exact ⟨2^(n+1)-1, by simpa using FourSplitPlan.split (u := 0) n .empty⟩

/-- Minimum over the standard split recurrence, independently of any distance
lower bound or conjecture. -/
noncomputable def frameFour (n : Nat) := (least_witness (has_plan n)).choose

theorem frameFour_spec (n : Nat) :
    FourSplitPlan n (frameFour n) ∧ ∀ l, FourSplitPlan n l → frameFour n ≤ l :=
  (least_witness (has_plan n)).choose_spec

theorem frameFour_costs (n : Nat) : FourPegCosts n (frameFour n) :=
  costs_of_four_plan (frameFour_spec n).1

/-- Compose any two tower transfer algorithms. Their budgets may
come from actual shortcuts in either part of the split. -/
theorem split_transfer {p u k f g : Nat} (hp : 3 ≤ p+1)
    (small : ∀ a b : Fin (p+1), Reach (n := u) (fun _ => a) (fun _ => b) f)
    (large : ∀ a b : Fin p, Reach (n := k) (fun _ => a) (fun _ => b) g)
    (a b : Fin (p+1)) :
    Reach (n := u+k) (fun _ => a) (fun _ => b) (2*f+g) := by
  obtain ⟨s,sa,sb⟩ := spare_peg hp a b
  have first := (small a s).above_fixed (k := k) (fun _ => a)
  have mid := under_parked (j := u) (large (removePeg s a sa.symm) (removePeg s b sb.symm)) s
  simp only [Function.comp_def,include_remove] at mid
  have last := (small s b).above_fixed (k := k) (fun _ => b)
  rw [uniform] at first last
  exact ((first.trans mid).trans last).weaken (by omega)

/-- Five-peg instance with the four-peg split-plan budget. -/
theorem split_transfer_five {u f : Nat} (k : Nat)
    (small : ∀ a b : Fin 5, Reach (n := u) (fun _ => a) (fun _ => b) f) (a b : Fin 5) :
    Reach (n := u+k) (fun _ => a) (fun _ => b) (2*f+frameFour k) :=
  split_transfer (by decide) small (frameFour_costs k).transfer a b

/-- Prepare any prescribed board starting with a full tower. -/
def CornerUpper (n p budget : Nat) :=
  ∀ (A : Fin p) (c : Board n p), Reach (fun _ => A) c budget

/-- Park the smaller tower on a peg absent from the larger target.
After preparing the larger ranks, unpack the smaller ones onto their
specified pegs, which may include the source and the parking peg. -/
theorem prepare_split {p j k F G L : Nat}
    (transfer : ∀ a b : Fin (p+1), Reach (n := j) (fun _ => a) (fun _ => b) F)
    (larger : CornerUpper k p G) (smaller : CornerUpper j (p+1) L)
    (free : ∀ (A : Fin (p+1)) (v : Board k (p+1)), ∃ R, A ≠ R ∧ ∀ i, v i ≠ R) :
    CornerUpper (j+k) (p+1) (F+G+L) := by
  intro A c
  obtain ⟨R,ar,off⟩ := free A (highPart (j := j) c)
  have first := (transfer A R).above_fixed (k := k) (fun _ => A)
  let middle : Board k p := fun i => removePeg R (highPart (j := j) c i) (off i)
  have prep := under_parked (j := j) (larger (removePeg R A ar) middle) R
  have last := (smaller R (lowPart (k := k) c)).above_fixed (highPart (j := j) c)
  have endBig : includePeg R ∘ middle = highPart (j := j) c := by
    funext i; simp [middle,include_remove]
  rw [endBig] at prep
  simp only [Function.comp_def,include_remove] at prep
  rw [uniform] at first
  rw [split_board] at last
  exact (first.trans prep).trans last

/-- A free-endpoint path can be started with any specified hole, and
each disk ends on a different peg from the one it started on. -/
def ChangingPath (n p f : Nat) := ∀ hole : Fin p, ∃ c d : Board n p,
  (∀ i, c i ≠ hole) ∧ (∀ i, c i ≠ d i) ∧ Reach c d f

private def swapPeg (s t x : Fin p) := if x=s then t else if x=t then s else x

private theorem swap_inj (s t a b : Fin p) (e : swapPeg s t a=swapPeg s t b) : a=b := by
  have twice (x : Fin p) : swapPeg s t (swapPeg s t x)=x := by
    by_cases eq : s=t
    · subst t; by_cases h : x=s <;> simp [swapPeg,h]
    · by_cases h : x=s <;> by_cases j : x=t <;> simp_all [swapPeg,Ne.symm eq]
  simpa only [twice] using congrArg (swapPeg s t) e

private theorem rename_reach {n p f : Nat} {c d : Board n p} (path : Reach c d f)
    (σ : Fin p → Fin p) (inj : ∀ a b, σ a=σ b → a=b) : Reach (σ ∘ c) (σ ∘ d) f := by
  obtain ⟨ms,legal,last,price⟩ := path
  obtain ⟨xs,hx,ex,len⟩ := rename_pegs σ inj c ms legal
  rw [last] at ex
  exact ⟨xs,hx,ex,len ▸ price⟩

/-- Reverse a preparation while interchanging the source with a second
peg empty at its end. This gathers the prepared disks on that peg. -/
theorem Reach.reflect_to {n : Nat} {A V : Fin p} {c : Board n p} {f : Nat}
    (path : Reach (fun _ => A) c f) (off : ∀ i, c i ≠ A ∧ c i ≠ V) :
    Reach c (fun _ => V) f := by
  have back := rename_reach path.back (swapPeg A V) (swap_inj A V)
  have fixed : swapPeg A V ∘ c = c := by
    funext i; simp [Function.comp_apply,swapPeg,(off i).1,(off i).2]
  rw [fixed] at back
  simpa [Function.comp_def,swapPeg] using back

theorem transfer_on_any_pair {n f : Nat} {a b : Fin p} (ne : a ≠ b)
    (path : Reach (n := n) (fun _ => a) (fun _ => b) f) (s t : Fin p) :
    Reach (n := n) (fun _ => s) (fun _ => t) f := by
  by_cases st : s=t
  · subst t; exact (Reach.refl _).weaken (Nat.zero_le _)
  let v := swapPeg a s b
  have first : swapPeg a s a=s := by simp [swapPeg]
  have distinct : s ≠ v := fun e => ne (swap_inj a s _ _ (first.trans e))
  have twice := rename_reach (rename_reach path _ (swap_inj a s)) _ (swap_inj v t)
  change Reach (fun _ => swapPeg v t (swapPeg a s a)) (fun _ => swapPeg v t v) f at twice
  have fixed : swapPeg v t s=s := by simp [swapPeg,distinct,st]
  have target : swapPeg v t v=t := by simp [swapPeg]
  rwa [first,fixed,target] at twice

private theorem changing_of_one_hole {n p f : Nat} {c d : Board n p} {h : Fin p}
    (empty : ∀ i, c i ≠ h) (changed : ∀ i, c i ≠ d i) (path : Reach c d f) :
    ChangingPath n p f := by
  intro hole
  let σ := swapPeg h hole
  have maps : σ h=hole := by simp [σ,swapPeg]
  exact ⟨σ ∘ c,σ ∘ d,fun i e => empty i (swap_inj h hole _ _ (e.trans maps.symm)),
    fun i e => changed i (swap_inj h hole _ _ e),rename_reach path σ (swap_inj h hole)⟩

theorem changing_single : ChangingPath 1 2 1 := by
  let c : Board 1 2 := fun _ => 0
  let d : Board 1 2 := fun _ => 1
  apply changing_of_one_hole (c := c) (d := d) (h := 1)
    (fun _ => (by decide : (0 : Fin 2) ≠ 1)) (fun _ => (by decide : (0 : Fin 2) ≠ 1))
  refine ⟨[(0,1)],⟨⟨by decide,?_⟩,True.intro⟩,?_,by decide⟩
  · intro i hi; have := i.isLt; change i.val < 0 at hi; omega
  · funext i; have eq : i=0 := by omega
    simp [c,d,run,place,eq]

/-- Add a largest marker and a group of j smaller disks. Reversing a
true evacuation gathers this group on the new peg, leaving the old
path free to use all the other pegs. -/
theorem changing_extend {n p f j e : Nat} (old : ChangingPath n p f)
    {P Q : Fin (p+1)} (ne : P ≠ Q) (ev : EvacuationLength j P Q e) :
    ChangingPath (j+n+1) (p+1) (1+e+f) := by
  obtain ⟨a,b,hole,changed,middle⟩ := old (removePeg P Q ne.symm)
  obtain ⟨ms,legal,free,len⟩ := ev
  let small := run (fun _ => P) ms
  let c := joinRanks small (includePeg P ∘ a)
  let d := joinRanks (j := j) (fun _ => P) (includePeg P ∘ b)
  have cleared (i : Fin (j+n)) : c i ≠ P ∧ c i ≠ Q := by
    unfold c joinRanks
    split
    · exact free _
    · rename_i hi
      let t : Fin n := ⟨i.val-j,by omega⟩
      exact ⟨(include_other P _).symm,fun h => hole t
        (include_inj P _ _ (h.trans (include_remove P Q ne.symm).symm))⟩
  have moved (i : Fin (j+n)) : c i ≠ d i := by
    unfold c d joinRanks
    split
    · exact (free _).1
    · exact fun h => changed _ (include_inj P _ _ h)
  have gather : Reach small (fun _ => P) e :=
    (show Reach (fun _ => P) small e from ⟨ms,legal,rfl,Nat.le_of_eq len⟩).back
  have rest : Reach c d (e+f) :=
    (gather.above_fixed (includePeg P ∘ a)).trans (under_parked middle P)
  have pivot : Legal (withBase c Q) (Fin.last _,P) := by
    refine ⟨by simpa [withBase] using ne.symm,?_⟩
    intro i hi
    let t : Fin (j+n) := ⟨i.val,hi⟩
    have eq : i=t.castSucc := Fin.ext rfl
    simpa [eq,withBase] using And.intro (cleared t).2 (cleared t).1
  have switch : place (withBase c Q) (Fin.last _) P = withBase c P := by
    funext i
    refine Fin.lastCases ?_ (fun t => ?_) i
    · simp [withBase,place]
    · have other : t.castSucc ≠ Fin.last _ := by have := Fin.castSucc_lt_last t; omega
      simp [withBase,place,other]
  obtain ⟨xs,lx,ex,cost⟩ := rest
  obtain ⟨ys,ly,ey,cy⟩ := lift_over_base c P xs lx
  rw [ex] at ey
  apply changing_of_one_hole (c := withBase c Q) (d := withBase d P) (h := P)
  · intro i; exact Fin.lastCases (by simpa [withBase] using ne.symm)
      (fun t => by simpa [withBase] using (cleared t).1) i
  · intro i; exact Fin.lastCases (by simpa [withBase] using ne.symm)
      (fun t => by simpa [withBase] using moved t) i
  · exact ⟨(Fin.last _,P)::ys,⟨pivot,switch ▸ ly⟩,by simpa only [run,switch] using ey,
      by simp only [List.length_cons,cy]; omega⟩

theorem ChangingPath.lower_le {n p f G : Nat} (path : ChangingPath n p f) (hole : Fin p)
    (lower : EssentialLowerBound n p G) : G ≤ f := by
  obtain ⟨c,d,_,moved,ms,legal,last,cost⟩ := path hole
  apply Nat.le_trans (lower c ms legal ?_) cost
  intro i
  by_cases h : ∃ m ∈ ms, m.1=i
  · exact h
  · have idle := run_stationary c i ms (fun m hm eq => h ⟨m,hm,eq⟩)
    rw [last] at idle
    exact False.elim (moved i idle.symm)

/-- Two distinct pegs carry no disks. -/
def TwoEmpty {n : Nat} (c : Board n p) := ∃ Q R, Q ≠ R ∧ ∀ i, c i ≠ Q ∧ c i ≠ R

/-- Park the low ranks on one empty peg. The high ranks retain the other
empty peg on the reduced board. The split need not be an optimal Frame-Stewart split. -/
theorem split_gather_two_empty (u k B C f : Nat)
    (gather : ∀ c : Board u (p+1), TwoEmpty c → ∀ t, Reach c (fun _ => t) B)
    (middle : ∀ c : Board k p, EmptyPeg c → ∀ t, Reach c (fun _ => t) C)
    (tower : ∀ a b : Fin (p+1), Reach (n := u) (fun _ => a) (fun _ => b) f)
    (c : Board (u+k) (p+1)) (empty : TwoEmpty c) (target : Fin (p+1)) :
    Reach c (fun _ => target) (B+C+f) := by
  obtain ⟨Q,R,diff,qt,free⟩ : ∃ Q R, Q ≠ R ∧ target ≠ Q ∧ ∀ i, c i ≠ Q ∧ c i ≠ R := by
    obtain ⟨a,b,ab,h⟩ := empty
    by_cases same : target=a
    · exact ⟨b,a,ab.symm,same ▸ ab,fun i => (h i).symm⟩
    · exact ⟨a,b,ab,same,h⟩
  have small := (gather (lowPart c) ⟨Q,R,diff,fun _ => free _⟩ Q).above_fixed (highPart c)
  rw [split_board] at small
  let hi : Board k p := fun i => removePeg Q (highPart (j := u) c i) (free _).1
  have hole : EmptyPeg hi := by
    refine ⟨removePeg Q R diff.symm,fun i eq => ?_⟩
    have same := congrArg (includePeg Q) eq
    simp only [hi,highPart,include_remove] at same
    exact (free _).2 same
  have mid := under_parked (j := u) (middle hi hole (removePeg Q target qt)) Q
  simp only [hi,highPart,Function.comp_def,include_remove] at mid
  have last := (tower Q target).above_fixed (k := k) (fun _ => target)
  rw [uniform] at last
  exact (small.trans mid).trans last

theorem split_gather_five (u k B f : Nat)
    (gather : ∀ c : Board u 5, TwoEmpty c → ∀ t, Reach c (fun _ => t) B)
    (tower : ∀ a b : Fin 5, Reach (n := u) (fun _ => a) (fun _ => b) f)
    (c : Board (u+k) 5) (empty : TwoEmpty c) (target : Fin 5) :
    Reach c (fun _ => target) (B+3*frameFour k+f) :=
  split_gather_two_empty u k B _ f gather (frameFour_costs k).gather tower c empty target

/-- If only the first t ranks may be displaced, gather them while leaving
larger ranks on their target. At most one tower transfer and one single
move per displaced level are needed, even from an arbitrary board. -/
theorem gather_prefix_of_transfers (hp : 3 ≤ p+1) (t U : Nat)
    (tower : ∀ j, j < t → ∀ a b : Fin (p+1), Reach (n := j) (fun _ => a) (fun _ => b) U)
    (n : Nat) (c : Board n (p+1)) (target : Fin (p+1)) (fixed : ∀ i, t ≤ i.val → c i = target) :
    Reach c (fun _ => target) (min t n * (U+1)) := by
  induction n generalizing target with
  | zero =>
    have eq : c = fun _ => target := funext (fun i => Fin.elim0 i)
    rw [eq]; simpa using Reach.refl (n := 0) (fun _ => target)
  | succ n ih =>
    let old := highPart (j := n) (k := 1) c 0
    have base : highPart (j := n) (k := 1) c = fun _ => old := by
      funext i; have eq : i = 0 := by omega
      rw [eq]
    by_cases same : old = target
    · have r := (ih (lowPart (k := 1) c) target (fun i hi => fixed _ hi)).above_fixed (highPart (j := n) c)
      rw [split_board,base,same,uniform] at r
      exact r.weaken (Nat.mul_le_mul_right _ (by omega))
    · have lt : n < t := by
        apply Nat.lt_of_not_ge
        intro le
        exact same (fixed ⟨n+0,by omega⟩ (by simpa using le))
      obtain ⟨s,so,st⟩ := spare_peg hp old target
      have first := (ih (lowPart (k := 1) c) s (fun i hi => by have := i.isLt; omega)).above_fixed (highPart (j := n) c)
      rw [split_board,base] at first
      have last := (tower n lt s target).above_fixed (k := 1) (fun _ => target)
      rw [uniform] at last
      apply ((first.trans (move_base s old target so st same)).trans last).weaken
      rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),Nat.succ_mul]
      omega

theorem gather_five_prefix (t U : Nat)
    (tower : ∀ j, j < t → ∀ a b : Fin 5, Reach (n := j) (fun _ => a) (fun _ => b) U)
    (n : Nat) (c : Board n 5) (target : Fin 5) (fixed : ∀ i, t ≤ i.val → c i = target) :
    Reach c (fun _ => target) (min t n * (U+1)) :=
  gather_prefix_of_transfers (p := 4) (by decide) t U tower n c target fixed

private theorem shorter_plan {n f : Nat} (plan : FourSplitPlan n f) (positive : 0 < n) :
    ∃ l, FourSplitPlan (n-1) l ∧ l ≤ f := by
  cases plan with
  | empty => omega
  | @split u s v small =>
    cases v with
    | zero => exact ⟨s, by simpa using small, by omega⟩
    | succ v =>
      refine ⟨2*s+(2^(v+1)-1), ?_, ?_⟩
      · simpa [← Nat.add_assoc] using FourSplitPlan.split v small
      · rw [Nat.pow_succ 2 (v+1)]; omega

theorem frameFour_mono {i j : Nat} (h : i ≤ j) : frameFour i ≤ frameFour j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have plan := (frameFour_spec (i+(d+1))).1
    obtain ⟨l, sm, le⟩ := shorter_plan plan (by omega)
    have min := (frameFour_spec (i+d)).2 l (by simpa [← Nat.add_assoc] using sm)
    exact Nat.le_trans (ih (by omega)) (Nat.le_trans min le)

def markCount {n : Nat} (kind : MarkKind) (blocks : List (ParkingBlock n)) :=
  blocks.countP (fun b => decide (b.kind = kind))

theorem partition_marks {n : Nat} (bs : List (ParkingBlock n)) :
    bs.length = markCount .ordinary bs + markCount .designated bs + markCount .auxiliary bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases h : b.kind <;> simp [markCount, h] at ih ⊢ <;> omega

theorem no_designated {n : Nat} (bs : List (ParkingBlock n)) (none : ∀ b ∈ bs, b.kind ≠ .designated) :
    markCount .designated bs = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h := none b List.mem_cons_self
    have t := ih (fun u hu => none u (by simp [hu]))
    simpa [markCount, List.countP_cons, h] using t

/-- Only the first block after the middle may start at the last designated
mark. There are at most two auxiliary endpoint pieces. Ordinary marks
strictly inside the middle only increase the available budget. -/
theorem exterior_mark_count {n : Nat} (pre mid post : List (ParkingBlock n))
    (beforeFirst : ∀ b ∈ pre, b.kind ≠ .designated)
    (afterLast : ∀ b ∈ post.drop 1, b.kind ≠ .designated)
    (ends : markCount .auxiliary (pre++post) ≤ 2) :
    pre.length + post.length + 7 ≤ markCount .ordinary (pre++mid++post) + 10 := by
  have front := no_designated pre beforeFirst
  have rear : markCount .designated post ≤ 1 := by
    cases post with
    | nil => exact Nat.zero_le _
    | cons b bs =>
      have tail := no_designated bs afterLast
      simp only [markCount, List.countP_cons] at tail ⊢
      split <;> omega
  have a := partition_marks pre
  have b := partition_marks post
  simp only [markCount, List.countP_append] at *
  omega

/-- Equation (9) with the actual price of the j selected disks. -/
theorem marked_tracking_cost {n : Nat} (P : Fin 5) (A X : Fin 4) (Y big : List (Fin n))
    (unique : Y.Nodup) (sorted : big.Pairwise (· < ·)) (cross : ∀ d ∈ Y, ∀ e ∈ big, d < e)
    (J : Nat)
    (pre mid post : List (ParkingBlock n)) (c mark₀ mark₁ : Board n 5)
    (start : onFour P big c = fun _ => A)
    (first : mark₀ = run c (parkingMoves pre)) (last : mark₁ = run mark₀ (parkingMoves mid))
    (prefixValid : LegalParking P big c pre) (middleLegal : LegalPath mark₀ (parkingMoves mid))
    (off : Throughout (OffPeg P (Y++big)) mark₀ (parkingMoves mid))
    (suffixValid : LegalParking P big mark₁ post)
    (empty₀ : VacantOnFour P Y mark₀) (empty₁ : VacantOnFour P Y mark₁)
    (finish : Evacuated (fun q => q ≠ A ∧ q ≠ X) (onFour P big (run mark₁ (parkingMoves post))))
    (beforeFirst : ∀ b ∈ pre, b.kind ≠ .designated)
    (afterLast : ∀ b ∈ post.drop 1, b.kind ≠ .designated)
    (ends : markCount .auxiliary (pre++post) ≤ 2) :
    let y := Y.length
    let j := min y J
    let N := movesOf big (parkingMoves pre ++ parkingMoves mid ++ parkingMoves post)
    let M := movesOf Y (parkingMoves mid)
    y * evacuationDistance (j+big.length) A X ≤ y*(N+(markCount .ordinary (pre++mid++post)+10)*frameFour j)+j*M := by
  let y := Y.length
  let j := min y J
  obtain ⟨safe, sa, sx⟩ := spare_peg (by decide) A X
  have raw := tracking_inequality P A X safe sa sx Y big unique sorted cross j (frameFour j)
    (Nat.min_le_left ..) (frameFour_costs j) c pre post (parkingMoves mid) start mark₀ mark₁
    first last prefixValid middleLegal off suffixValid empty₀ empty₁ finish
  let N := movesOf big (parkingMoves pre ++ parkingMoves mid ++ parkingMoves post)
  let M := movesOf Y (parkingMoves mid)
  let E := (pre.length+post.length+7)*frameFour j
  change y * evacuationDistance (j+big.length) A X ≤ y*(N+E)+j*M at raw
  exact Nat.le_trans raw (Nat.add_le_add_right (Nat.mul_le_mul_left y (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (exterior_mark_count pre mid post beforeFirst afterLast ends)) N)) _)

/-- Equation (9) with the common mark budget (5). -/
theorem marked_tracking_bound {n : Nat} (P : Fin 5) (A X : Fin 4) (Y big : List (Fin n))
    (unique : Y.Nodup) (sorted : big.Pairwise (· < ·)) (cross : ∀ d ∈ Y, ∀ e ∈ big, d < e)
    (J a den : Nat)
    (pre mid post : List (ParkingBlock n)) (c mark₀ mark₁ : Board n 5)
    (start : onFour P big c = fun _ => A)
    (first : mark₀ = run c (parkingMoves pre)) (last : mark₁ = run mark₀ (parkingMoves mid))
    (prefixValid : LegalParking P big c pre) (middleLegal : LegalPath mark₀ (parkingMoves mid))
    (off : Throughout (OffPeg P (Y++big)) mark₀ (parkingMoves mid))
    (suffixValid : LegalParking P big mark₁ post)
    (empty₀ : VacantOnFour P Y mark₀) (empty₁ : VacantOnFour P Y mark₁)
    (finish : Evacuated (fun q => q ≠ A ∧ q ≠ X) (onFour P big (run mark₁ (parkingMoves post))))
    (beforeFirst : ∀ b ∈ pre, b.kind ≠ .designated)
    (afterLast : ∀ b ∈ post.drop 1, b.kind ≠ .designated)
    (ends : markCount .auxiliary (pre++post) ≤ 2)
    (budget : den * ((markCount .ordinary (pre++mid++post)+10) * frameFour J) ≤ a) :
    let y := Y.length
    let j := min y J
    let N := movesOf big (parkingMoves pre ++ parkingMoves mid ++ parkingMoves post)
    let M := movesOf Y (parkingMoves mid)
    den * (y * evacuationDistance (j+big.length) A X) ≤ den * (y*N + j*M) + y*a := by
  let y := Y.length
  let j := min y J
  let N := movesOf big (parkingMoves pre ++ parkingMoves mid ++ parkingMoves post)
  let M := movesOf Y (parkingMoves mid)
  let E := (markCount .ordinary (pre++mid++post)+10)*frameFour j
  have raw := marked_tracking_cost P A X Y big unique sorted cross J pre mid post c mark₀ mark₁
    start first last prefixValid middleLegal off suffixValid empty₀ empty₁ finish beforeFirst afterLast ends
  change y * evacuationDistance (j+big.length) A X ≤ y*(N+E)+j*M at raw
  have he : den * E ≤ a := Nat.le_trans (Nat.mul_le_mul_left den (Nat.mul_le_mul_left _
    (frameFour_mono (Nat.min_le_right y J)))) budget
  change den * (y * evacuationDistance (j+big.length) A X) ≤ den * (y*N+j*M) + y*a
  calc
    _ ≤ den * (y*(N+E) + j*M) := Nat.mul_le_mul_left den raw
    _ = den * (y*N+j*M) + y*(den*E) := by simp only [Nat.mul_add]; rw [Nat.mul_left_comm den y E]; omega
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left y he) _

end Hanoi

end ModHanoiFourPeg

section ModHanoiFivePeg

/-! The five-peg Frame–Stewart recurrence gives upper bounds on actual
transfers. No optimality assumption for five pegs enters preparation. -/
namespace Hanoi

inductive FiveSplitPlan : Nat → Nat → Prop where
  | empty : FiveSplitPlan 0 0
  | split {u f : Nat} (v : Nat) (small : FiveSplitPlan u f) :
      FiveSplitPlan (u+(v+1)) (2*f+frameFour (v+1))

theorem has_five_plan (n : Nat) : ∃ f, FiveSplitPlan n f := by
  cases n with
  | zero => exact ⟨_,.empty⟩
  | succ v => exact ⟨frameFour (v+1),by simpa using FiveSplitPlan.split (u := 0) v .empty⟩

noncomputable def frameFive (n : Nat) := (least_witness (has_five_plan n)).choose

theorem frameFive_spec (n : Nat) :
    FiveSplitPlan n (frameFive n) ∧ ∀ f, FiveSplitPlan n f → frameFive n ≤ f :=
  (least_witness (has_five_plan n)).choose_spec

theorem frameFive_transfer (n : Nat) (a b : Fin 5) :
    Reach (n := n) (fun _ => a) (fun _ => b) (frameFive n) := by
  suffices h : ∀ {j f}, FiveSplitPlan j f → ∀ s t : Fin 5, Reach (n := j) (fun _ => s) (fun _ => t) f from
    h (frameFive_spec n).1 a b
  intro j f plan
  induction plan with
  | empty =>
    intro s t
    have eq : (fun _ : Fin 0 => s) = (fun _ => t) := funext (fun i => Fin.elim0 i)
    rw [eq]; exact Reach.refl _
  | split v _ ih => exact split_transfer_five (v+1) ih

theorem frameFive_prepare (t n : Nat) (c : Board n 5) (target : Fin 5)
    (fixed : ∀ i, t ≤ i.val → c i = target) :
    Reach c (fun _ => target) (t*(frameFive t + 1)) := by
  have tower (j : Nat) (lt : j < t) (a b : Fin 5) :
      Reach (n := j) (fun _ => a) (fun _ => b) (frameFive t) := by
    let f : Fin j → Fin t := fun i => ⟨i.val,Nat.lt_trans i.isLt lt⟩
    obtain ⟨ms,hl,he,hc⟩ := frameFive_transfer t a b
    obtain ⟨replay,legal,last,cost⟩ := project_selected f (fun _ _ h => h)
      (fun _ => true) (fun _ => rfl) (fun _ => a) ms hl
    rw [he] at last
    refine ⟨replay,legal,last,Nat.le_trans ?_ hc⟩
    simpa using cost
  exact (gather_five_prefix t _ tower n c target fixed).weaken
    (Nat.mul_le_mul_right _ (Nat.min_le_left ..))

end Hanoi

end ModHanoiFivePeg

section ModHanoiIntervalBound

/-! The reciprocal-sum estimate for 41 ≤ z < 400 in bottom-size.md.
All bounds are expressed with integer numerators and a common denominator.
No interval uses a floating-point estimate. -/
namespace Hanoi.IntervalBound

def tri (v : Nat) := v * (v + 1) / 2

/-- Four-peg Frame–Stewart value at y = tri v + k for 0 ≤ k ≤ v. -/
def four (v k : Nat) := if v = 0 then 0 else (v - 1 + k) * 2^v + 1

/-- Grosu's four-peg essential-distance formula, used here only for y ≥ 79. -/
def distanceFormula (v k : Nat) := (four v k + 7) / 4

def sumFrom (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f a + sumFrom f (a+1) n

private theorem sum_scaled_le {f g : Nat → Nat} (s q a n : Nat)
    (h : ∀ i, a ≤ i → i < a+n → s * f i ≤ q * g i) :
    s * sumFrom f a n ≤ q * sumFrom g a n := by
  induction n generalizing a with
  | zero => simp [sumFrom]
  | succ n ih =>
    simp only [sumFrom, Nat.mul_add]
    exact Nat.add_le_add (h a (by omega) (by omega))
      (ih (a+1) (fun i hlo hhi => h i (by omega) (by omega)))

private theorem sum_const (c a n : Nat) : sumFrom (fun _ => c) a n = n*c := by
  induction n generalizing a with
  | zero => simp [sumFrom]
  | succ n ih => simp [sumFrom, ih, Nat.succ_mul, Nat.add_comm]

def block (w : Nat → Nat → Nat) (start v : Nat) :=
  sumFrom (fun k => if start ≤ tri v + k then w v k else 0) 0 (v+1)

private theorem block_scaled_le {f g : Nat → Nat → Nat} {lo start : Nat}
    (hlo : lo ≤ start) (s q v : Nat)
    (h : ∀ k, k ≤ v → s * f v k ≤ q * g v k) :
    s * block f start v ≤ q * block g lo v := by
  apply sum_scaled_le
  intro k _ hk
  by_cases hs : start ≤ tri v + k
  · have hl : lo ≤ tri v + k := by omega
    simpa [hs, hl] using h k (by omega)
  · simp [hs]

private theorem high_block {w : Nat → Nat → Nat} {q v : Nat} (hv : 17 ≤ v)
    (budget : ∀ k, k ≤ v → distanceFormula v k * w v k ≤ q) (start : Nat) :
    2 * 2^v * block w start v ≤ 9*q := by
  have hterms (k : Nat) (hk : k ≤ v) :
      ((v-1)*2^v) * (if start ≤ tri v + k then w v k else 0) ≤ 4*q := by
    by_cases hs : start ≤ tri v + k
    · simp only [hs, ite_true]
      have hc : (v-1)*2^v ≤ 4 * distanceFormula v k := by
        have hbase := Nat.mul_le_mul_right (2^v) (Nat.le_add_right (v-1) k)
        simp only [distanceFormula, four, ite_eq_right (show v ≠ 0 by omega)]
        omega
      calc
        _ ≤ (4 * distanceFormula v k) * w v k := Nat.mul_le_mul_right _ hc
        _ ≤ 4*q := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 4 (budget k hk)
    · simp [hs]
  have hsum := sum_scaled_le (f := fun k => if start ≤ tri v+k then w v k else 0)
    (g := fun _ => 1) ((v-1)*2^v) (4*q) 0 (v+1)
    (fun k _ hk => by simpa using hterms k (by omega))
  rw [sum_const] at hsum
  change (v-1)*2^v*block w start v ≤ 4*q*((v+1)*1) at hsum
  have hratio : 2*(4*(v+1)) ≤ (v-1)*9 := by omega
  apply Nat.le_of_mul_le_mul_left (c := v-1) _ (by omega)
  calc
    _ = 2*((v-1)*2^v*block w start v) := by ac_rfl
    _ ≤ 2*(4*q*((v+1)*1)) := Nat.mul_le_mul_left _ hsum
    _ = (2*(4*(v+1)))*q := by simp only [Nat.mul_one]; ac_rfl
    _ ≤ ((v-1)*9)*q := Nat.mul_le_mul_right _ hratio
    _ = _ := by ac_rfl

/-- Geometric bound, uniform in the number of subsequent blocks. -/
theorem high_tail {w : Nat → Nat → Nat} {q v : Nat} (hv : 17 ≤ v) (start len : Nat)
    (budget : ∀ i k, k ≤ i → distanceFormula i k * w i k ≤ q) :
    2^v * sumFrom (block w start) v len ≤ 9*q := by
  induction len generalizing v with
  | zero => simp [sumFrom]
  | succ len ih =>
    have hfirst := high_block hv (budget v) start
    have hnext := ih (v := v+1) (by omega)
    rw [Nat.pow_succ] at hnext
    simp only [sumFrom, Nat.mul_add]
    simp only [Nat.mul_assoc, Nat.mul_comm (2^v) 2] at hfirst hnext
    omega

theorem tri_succ (v : Nat) : tri (v+1) = tri v + v+1 := by
  simp only [tri,Nat.succ_mul,Nat.mul_succ]
  omega

private theorem sumFrom_zero {f : Nat → Nat} (a n : Nat)
    (zero : ∀ i, a ≤ i → i < a+n → f i = 0) : sumFrom f a n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [sumFrom,zero a (by omega) (by omega),ih (a+1) (fun i hl hh => zero i (by omega) (by omega)),Nat.zero_add]

theorem sumFrom_split (f : Nat → Nat) (a m n : Nat) :
    sumFrom f a (m+n) = sumFrom f a m + sumFrom f (a+m) n := by
  induction m generalizing a with
  | zero => simp [sumFrom]
  | succ m ih => rw [Nat.succ_add,sumFrom,sumFrom,ih]; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Bound the entire truncated sum, even if the truncation is below v.
When tri v ≤ start, all earlier triangular blocks vanish identically. -/
theorem cutoff_tail {w : Nat → Nat → Nat} {q v : Nat} (hv : 17 ≤ v) (start len : Nat)
    (cut : tri v ≤ start) (budget : ∀ i k, k ≤ i → distanceFormula i k * w i k ≤ q) :
    2^v * sumFrom (block w start) 0 len ≤ 9*q := by
  have mono (i j : Nat) (le : i ≤ j) : tri i ≤ tri j := by
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [tri_succ]; omega
  have zero (m : Nat) (sm : m ≤ v) : sumFrom (block w start) 0 m = 0 := by
    apply sumFrom_zero
    intro i _ hi
    have below := mono (i+1) v (by omega)
    rw [tri_succ] at below
    apply sumFrom_zero
    intro k _ hk
    exact ite_eq_right (by omega)
  by_cases short : len ≤ v
  · simp [zero len short]
  · have split := sumFrom_split (block w start) 0 v (len-v)
    rw [show v+(len-v) = len by omega,zero v (Nat.le_refl _),Nat.zero_add,Nat.zero_add] at split
    rw [split]
    exact high_tail hv start (len-v) budget

/-- The two reciprocal tails used for C=81 and C=256 in the explicit
cutoff. As elsewhere, the weights clear arbitrary common denominators. -/
theorem explicit_tails {w : Nat → Nat → Nat} {q : Nat} (len : Nat)
    (budget : ∀ i k, k ≤ i → distanceFormula i k * w i k ≤ q) :
    2^17 * sumFrom (block w 160) 0 len ≤ 9*q ∧ 2^31 * sumFrom (block w 510) 0 len ≤ 9*q :=
  ⟨cutoff_tail (by decide) 160 len (by decide) budget, cutoff_tail (by decide) 510 len (by decide) budget⟩

def scale : Nat := 2^80
def rounded (v k : Nat) := scale / distanceFormula v k + 1

/-- Per-term rounding, including the scale factor for arbitrary denominators. -/
private theorem rounded_bound (q value v k : Nat) (h : distanceFormula v k * value ≤ q) :
    scale * value ≤ q * rounded v k := by
  let d := distanceFormula v k
  have hd : 0 < d := by dsimp [d, distanceFormula]; omega
  have hu : scale ≤ d * rounded v k := by
    change scale ≤ d * (scale / d + 1)
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod scale d
    have := Nat.mod_lt scale hd
    omega
  calc
    _ ≤ (d * rounded v k) * value := Nat.mul_le_mul_right _ hu
    _ = (d * value) * rounded v k := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ h

def cap (lo : Nat) :=
  sumFrom (block rounded lo) 0 40 + 9 * 2^40

/-- From block 0 through block 39+len. Zero weights represent omitted terms,
so any finite truncation of the reciprocal sum can be cleared of denominators. -/
theorem cap_bounds_weights {w : Nat → Nat → Nat} {q lo start : Nat} (hlo : lo ≤ start)
    (len : Nat) (budget : ∀ v k, k ≤ v → distanceFormula v k * w v k ≤ q) :
    scale * (sumFrom (block w start) 0 40 + sumFrom (block w start) 40 len) ≤ q * cap lo := by
  have hpre := sum_scaled_le scale q 0 40 (fun v _ _ =>
    block_scaled_le hlo scale q v (fun k hk => rounded_bound _ _ _ _ (budget v k hk)))
  have htail := Nat.mul_le_mul_left (2^40) (high_tail (v := 40) (by decide) start len budget)
  have hs : scale = 2^40 * 2^40 := by decide
  calc
    _ = scale * sumFrom (block w start) 0 40 +
        (2^40 * 2^40) * sumFrom (block w start) 40 len := by rw [Nat.mul_add, ← hs]
    _ ≤ q * sumFrom (block rounded lo) 0 40 + 2^40*(9*q) :=
      Nat.add_le_add hpre (by simpa only [Nat.mul_assoc] using htail)
    _ = _ := by unfold cap; rw [Nat.mul_add]; congr 1; ac_rfl

structure Row where
  lo : Nat
  hi : Nat
  v : Nat
  k : Nat

def Row.j (r : Row) := tri r.v + r.k

def rows : List Row := [
  ⟨41,41,10,0⟩, ⟨42,42,9,8⟩, ⟨43,43,9,8⟩, ⟨44,44,9,8⟩,
  ⟨45,46,10,2⟩, ⟨47,49,10,7⟩, ⟨50,54,11,0⟩, ⟨55,62,12,0⟩,
  ⟨63,74,12,12⟩, ⟨75,92,14,0⟩, ⟨93,121,16,0⟩, ⟨122,170,19,0⟩,
  ⟨171,253,23,0⟩, ⟨254,399,28,24⟩]

def valid (r : Row) : Bool := decide (r.k ≤ r.v ∧ r.hi < r.j ∧ r.j ≤ 2*r.lo ∧
  4 * four r.v r.k * cap (2*r.lo-3) + scale < 4*(r.j-r.hi)*scale)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked_rows : rows.all valid = true := by decide

set_option maxRecDepth 10000 in
private theorem covered : (List.range 359).all (fun i =>
    rows.any (fun r => decide (r.lo ≤ 41+i ∧ 41+i ≤ r.hi))) = true := by decide

/-- For every z in the manuscript's finite interval there is a split j and a
uniform bound C/scale on the sum starting at 2z-3. The strict margin exceeds
1/4 even at this upper bound. The combinatorial distance formula is separate. -/
theorem interval_certificate_bounded (z : Nat) (hlo : 41 ≤ z) (hhi : z < 400) :
    ∃ v k C, k ≤ v ∧ z < tri v+k ∧ tri v+k ≤ 2*z ∧ tri v+k ≤ 430 ∧
      4*four v k*C + scale < 4*(tri v+k-z)*scale ∧
      ∀ (w : Nat → Nat → Nat) (q len : Nat),
        (∀ a b, b ≤ a → distanceFormula a b * w a b ≤ q) →
        scale * (sumFrom (block w (2*z-3)) 0 40 + sumFrom (block w (2*z-3)) 40 len) ≤ q*C := by
  have mem : z-41 ∈ List.range 359 := List.mem_range.mpr (by omega)
  have hit := List.all_eq_true.mp covered (z-41) mem
  obtain ⟨r, hr, hz⟩ := List.any_eq_true.mp hit
  have hh : r.lo ≤ z ∧ z ≤ r.hi := by
    have := of_decide_eq_true hz
    rwa [show 41+(z-41) = z by omega] at this
  have hv := of_decide_eq_true (List.all_eq_true.mp checked_rows r hr)
  obtain ⟨hk, hj, h2, hcap⟩ := hv
  refine ⟨r.v, r.k, cap (2*r.lo-3), hk, ?_, ?_, ?_, ?_, ?_⟩
  · change z < r.j; omega
  · change r.j ≤ 2*z; omega
  · have maxRow : rows.all (fun row => decide (row.j ≤ 430)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp maxRow _ hr)
  · apply Nat.lt_of_lt_of_le hcap
    exact Nat.mul_le_mul_right scale (Nat.mul_le_mul_left 4 (by change r.j-r.hi ≤ r.j-z; omega))
  · intro w q len budget
    exact cap_bounds_weights (by omega) len budget


theorem interval_certificate (z : Nat) (hlo : 41 ≤ z) (hhi : z < 400) :
    ∃ v k C, k ≤ v ∧ z < tri v+k ∧ tri v+k ≤ 2*z ∧
      4*four v k*C + scale < 4*(tri v+k-z)*scale ∧
      ∀ (w : Nat → Nat → Nat) (q len : Nat),
        (∀ a b, b ≤ a → distanceFormula a b * w a b ≤ q) →
        scale * (sumFrom (block w (2*z-3)) 0 40 + sumFrom (block w (2*z-3)) 40 len) ≤ q*C := by
  obtain ⟨v,k,C,hk,lo,hi,_,gap,cap⟩ := interval_certificate_bounded z hlo hhi
  exact ⟨v,k,C,hk,lo,hi,gap,cap⟩

theorem coordinates (u : Nat) : ∃ v k, tri v+k=u ∧ k ≤ v ∧ v ≤ u := by
  induction u with
  | zero => exact ⟨0,0,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | succ u ih =>
    obtain ⟨v,k,eq,le,small⟩ := ih
    by_cases last : k = v
    · exact ⟨v+1,0,by rw [tri_succ]; omega,by omega,by omega⟩
    · exact ⟨v,k+1,by omega,by omega,by omega⟩

end Hanoi.IntervalBound

end ModHanoiIntervalBound

section ModHanoiFrameLevels

/-! Supporting lines and attaining plans for the Frame–Stewart recurrence.
All equalities here concern split-plan costs. Applying a lower bound to
arbitrary transfers requires a separate smaller-tower induction hypothesis. -/
namespace Hanoi.FrameLevels
open IntervalBound

def tet : Nat → Nat
  | 0 => 0
  | j+1 => tet j + tri (j+1)

theorem twice_tri (j : Nat) : 2*tri j = j*(j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [tri_succ]
    simp only [Nat.succ_mul,Nat.mul_add,Nat.mul_one] at ih ⊢
    omega

theorem two_level_difference (u : Nat) : tet (u+2)=tet u+(u+2)^2 := by
  have adjacent (i : Nat) : tri i+tri (i+1)=(i+1)^2 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [tri_succ (i+1)]
      have prev := tri_succ i
      simp only [Nat.pow_two,Nat.succ_mul,Nat.mul_succ] at ih ⊢
      omega
  change tet u+tri (u+1)+tri (u+2)=_
  rw [Nat.add_assoc,adjacent]

theorem tet_formula (j : Nat) : tet j = j*(j+1)*(j+2)/6 := by
  suffices h : 6*tet j = j*(j+1)*(j+2) by omega
  induction j with
  | zero => decide
  | succ j ih =>
    rw [tet,Nat.mul_add]
    have t := twice_tri (j+1)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at ih t ⊢
    omega

def costFour : Nat → Nat
  | 0 => 0
  | j+1 => 2*costFour j + (2^(j+1)-1)

def costFive : Nat → Nat
  | 0 => 0
  | j+1 => 2*costFive j + costFour (j+1)

private theorem three_base (n : Nat) : n ≤ 2^n-1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega

private theorem double_slope (j n : Nat) : 2^(j+1)*n = 2*(2^j*n) := by
  rw [Nat.pow_succ]; ac_rfl

theorem three_support (j n : Nat) : (2^j-1) + 2^j*n ≤ (2^n-1) + 2^j*j := by
  induction j generalizing n with
  | zero => simpa using three_base n
  | succ j ih =>
    cases n with
    | zero =>
      have h := Nat.mul_le_mul_left (2^(j+1)) (show 1 ≤ j+1 by omega)
      simpa using Nat.le_trans (Nat.sub_le (2^(j+1)) 1) (by simpa using h : 2^(j+1) ≤ 2^(j+1)*(j+1))
    | succ n =>
      have h := ih n
      rw [Nat.mul_succ (2^(j+1)) n,Nat.mul_succ (2^(j+1)) j,double_slope j n,double_slope j j]
      rw [Nat.pow_succ 2 j,Nat.pow_succ 2 n]
      have := Nat.two_pow_pos n; have := Nat.two_pow_pos j; omega

theorem combine_support {j u U k K f F d D : Nat}
    (small : F+2^j*u ≤ f+2^j*U) (large : D+2^(j+1)*k ≤ d+2^(j+1)*K) :
    (2*F+D) + 2^(j+1)*(u+k) ≤ (2*f+d) + 2^(j+1)*(U+K) := by
  simp only [Nat.mul_add,double_slope] at large ⊢
  omega

private theorem four_base {n f : Nat} (plan : FourSplitPlan n f) : n ≤ f := by
  induction plan with
  | empty => exact Nat.le_refl _
  | split v _ ih => have := three_base (v+1); omega

private theorem four_plan_support (j : Nat) {n f : Nat} (plan : FourSplitPlan n f) :
    costFour j + 2^j*n ≤ f + 2^j*tri j := by
  induction j generalizing n f with
  | zero => simpa [tri,costFour] using four_base plan
  | succ j ih =>
    have size : tri (j+1) = tri j+(j+1) := by rw [tri_succ]; omega
    cases plan with
    | empty =>
      simpa only [size,costFour,Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.sub_self] using
        combine_support (ih FourSplitPlan.empty) (three_support (j+1) 0)
    | split v small =>
      simpa only [size,costFour] using combine_support (ih small) (three_support (j+1) (v+1))

theorem four_support (j n : Nat) : costFour j + 2^j*n ≤ frameFour n + 2^j*tri j :=
  four_plan_support j (frameFour_spec n).1

private theorem four_attained (j e : Nat) (room : e ≤ j+1) :
    FourSplitPlan (tri j+e) (costFour j+2^j*e) := by
  induction j generalizing e with
  | zero =>
    have h : e=0 ∨ e=1 := by omega
    rcases h with rfl | rfl
    · exact .empty
    · exact FourSplitPlan.split (u := 0) 0 .empty
  | succ j ih =>
    by_cases fit : e ≤ j+1
    · have plan := FourSplitPlan.split j (ih e fit)
      have sz : tri (j+1)+e = (tri j+e)+(j+1) := by rw [tri_succ]; omega
      rw [sz,costFour,double_slope]
      exact (show 2*costFour j + (2^(j+1)-1) + 2*(2^j*e) = 2*(costFour j+2^j*e)+(2^(j+1)-1) by omega) ▸ plan
    · have eq : e=j+2 := by omega
      subst e
      have plan := FourSplitPlan.split (j+1) (ih (j+1) (Nat.le_refl _))
      have sz : tri (j+1)+(j+2) = (tri j+(j+1))+(j+2) := by rw [tri_succ]; omega
      rw [sz,costFour,double_slope,Nat.mul_succ (2^j) (j+1)]
      have pow : 2^(j+2) = 2^(j+1)*2 := Nat.pow_succ ..
      have p := Nat.pow_succ 2 j
      have := Nat.two_pow_pos j
      exact (show 2*costFour j + (2^(j+1)-1) + 2*(2^j*(j+1)+2^j) =
        2*(costFour j+2^j*(j+1))+(2^(j+2)-1) by omega) ▸ plan

theorem four_level (j e : Nat) (room : e ≤ j+1) :
    frameFour (tri j+e) = costFour j+2^j*e := by
  have lower := four_support j (tri j+e)
  rw [Nat.mul_add] at lower
  exact Nat.le_antisymm ((frameFour_spec _).2 _ (four_attained j e room)) (by omega)

private theorem five_base {n f : Nat} (plan : FiveSplitPlan n f) : n ≤ f := by
  induction plan with
  | empty => exact Nat.le_refl _
  | split v _ ih => have := four_base (frameFour_spec (v+1)).1; omega

theorem five_support (j n : Nat) :
    costFive j + 2^j*n ≤ frameFive n + 2^j*tet j := by
  suffices all : ∀ {m f}, FiveSplitPlan m f → costFive j + 2^j*m ≤ f + 2^j*tet j from
    all (frameFive_spec n).1
  induction j with
  | zero => intro m f plan; simpa [tet,costFive] using five_base plan
  | succ j ih =>
    intro m f plan
    cases plan with
    | empty =>
      have zero : frameFour 0 = 0 := Nat.eq_zero_of_le_zero ((frameFour_spec 0).2 0 .empty)
      simpa only [tet,costFive,zero,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using
        combine_support (ih FiveSplitPlan.empty) (four_support (j+1) 0)
    | split v small =>
      exact combine_support (ih small) (four_support (j+1) (v+1))

private theorem five_attained (j e : Nat) (room : e ≤ tri (j+1)) :
    FiveSplitPlan (tet j+e) (costFive j+2^j*e) := by
  induction j generalizing e with
  | zero =>
    change e ≤ 1 at room
    have h : e=0 ∨ e=1 := by omega
    rcases h with rfl | rfl
    · exact .empty
    · have plan := FiveSplitPlan.split (u := 0) 0 .empty
      have one : frameFour 1 = 1 := four_level 0 1 (by decide)
      simpa [tet,costFive,one] using plan
  | succ j ih =>
    let low := min e (tri (j+1))
    let high := e-low
    have sum : e = low+high := by dsimp [low,high]; omega
    have fits : high ≤ (j+1)+1 := by
      rw [tri_succ (j+1)] at room; dsimp [high,low]; omega
    let big := tri (j+1)+high
    have beq : big-1+1 = big := by dsimp [big]; rw [tri_succ]; omega
    have plan := FiveSplitPlan.split (big-1) (ih low (Nat.min_le_right ..))
    rw [beq] at plan
    have price : frameFour big = costFour (j+1)+2^(j+1)*high := four_level _ _ fits
    rw [price] at plan
    have sz : tet (j+1)+e = tet j+low+big := by simp only [tet,big]; omega
    rw [sz,costFive]
    have cost : 2*costFive j+costFour (j+1)+2^(j+1)*e =
        2*(costFive j+2^j*low)+(costFour (j+1)+2^(j+1)*high) := by
      rw [sum,Nat.mul_add,double_slope j low]; omega
    rw [cost]; exact plan

theorem five_level (j e : Nat) (room : e ≤ tri (j+1)) :
    frameFive (tet j+e) = costFive j+2^j*e := by
  have lower := five_support j (tet j+e)
  rw [Nat.mul_add] at lower
  exact Nat.le_antisymm ((frameFive_spec _).2 _ (five_attained j e room)) (by omega)

theorem costFour_succ (j : Nat) : costFour (j+1) = j*2^(j+1)+1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [costFour,ih,Nat.succ_mul j (2^(j+2)),Nat.pow_succ 2 (j+1),←Nat.mul_assoc j]
    have := Nat.two_pow_pos (j+1)
    omega

theorem costFive_succ (j : Nat) : costFive (j+1)+1 = (1+tri j)*2^(j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [costFive,costFour_succ,tri_succ,Nat.pow_succ 2 (j+1)]
    have decomp : 1+(tri j+j+1) = (1+tri j)+(j+1) := by omega
    rw [decomp,Nat.add_mul (1+tri j) (j+1),←Nat.mul_assoc (1+tri j),←ih]
    omega

theorem four_formula (j e : Nat) (room : e ≤ j) : frameFour (tri j+e) = four j e := by
  rw [four_level j e (by omega)]
  cases j with
  | zero => have := Nat.eq_zero_of_le_zero room; subst e; rfl
  | succ j => rw [costFour_succ]; simp [four,Nat.add_mul,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm]

theorem five_slope {j r e y : Nat} (level : r=tet j+e) (room : e ≤ tri (j+1)) (le : y ≤ r) :
    frameFive r ≤ frameFive (r-y) + 2^j*y := by
  have h := five_support j (r-y)
  have sum := congrArg (fun z => 2^j*z) (Nat.sub_add_cancel le)
  simp only [Nat.mul_add] at sum
  rw [level,Nat.mul_add] at sum
  rw [level,five_level j e room]
  rw [level] at h
  omega

theorem tet_mono {i j : Nat} (le : i ≤ j) : tet i ≤ tet j := by
  induction le with | refl => exact Nat.le_refl _ | step _ ih => rw [tet]; omega

theorem tri_mono {i j : Nat} (le : i ≤ j) : tri i ≤ tri j := by
  induction le with | refl => exact Nat.le_refl _ | step _ ih => rw [tri_succ]; omega

private theorem tri_square (j : Nat) : tri j ≤ j^2 := by
  have := Nat.mul_le_mul_left j (show j ≤ j+1 by omega)
  cases j with
  | zero => decide
  | succ j => simp [tri,Nat.pow_two,Nat.add_mul,Nat.mul_add]; omega

theorem tet_cube (j : Nat) : tet j ≤ j^3 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have bound := tri_square (j+1)
    rw [tet]
    calc
      _ ≤ j^3+(j+1)^2 := Nat.add_le_add ih bound
      _ ≤ (j+1)^3 := by simp [Nat.pow_succ,Nat.add_mul,Nat.mul_add]; omega

private theorem tri_next_square {j : Nat} (hj : 4 ≤ j) : tri (j+1) ≤ j^2 := by
  have h := Nat.mul_le_mul_right j hj
  simp [tri,Nat.pow_two,Nat.add_mul,Nat.mul_add]; omega

theorem contact_upper {j : Nat} (positive : 0 < j) : costFive j+1 ≤ j^2*2^j := by
  obtain ⟨w,rfl⟩ : ∃ w, j=w+1 := ⟨j-1,by omega⟩
  rw [costFive_succ]
  apply Nat.mul_le_mul_right
  have h := tri_square w
  simp [Nat.pow_two,Nat.mul_add,Nat.add_mul] at h ⊢; omega

theorem level_sizes {L e : Nat} (large : 4096 ≤ L) (room : e ≤ tri (L+1)) :
    32768 * 2^(L-1) ≤ frameFive (tet L+e) ∧
    frameFive (tet L+e) ≤ 2*(2^L)*L^2 := by
  obtain ⟨j,rfl⟩ : ∃ j, L=j+1 := ⟨L-1,by omega⟩
  have val := costFive_succ j
  have triLow := tri_mono (show 256 ≤ j by omega)
  change 32896 ≤ tri j at triLow
  have low := Nat.mul_le_mul_right (2^(j+1)) (show 32769 ≤ 1+tri j by omega)
  have high := tri_next_square (j := j+1) (by omega)
  have prev : 1+tri j ≤ (j+1)^2 := by
    have h := tri_square j
    simp [Nat.pow_two,Nat.mul_add,Nat.add_mul] at h ⊢; omega
  have coeff : (1+tri j)+e ≤ 2*(j+1)^2 := by omega
  have bound := Nat.mul_le_mul_right (2^(j+1)) coeff
  rw [Nat.add_mul,Nat.mul_comm e (2^(j+1))] at bound
  rw [five_level _ _ room]
  refine ⟨?_,?_⟩
  · simp only [Nat.add_sub_cancel]
    have p := Nat.pow_succ 2 j; have := Nat.two_pow_pos j; omega
  · rw [Nat.mul_right_comm 2 (2^(j+1))]
    omega

theorem pile_values : frameFive 2001 = 924844031 ∧ frameFive 7501 = 15857019256831 :=
  ⟨five_level 21 230 (by decide),five_level 34 361 (by decide)⟩

end Hanoi.FrameLevels

end ModHanoiFrameLevels

section ModHanoiPreparation

/-! Preparation from an arbitrary five-peg board supported on three pegs,
with the explicit level overhead of (2a). -/
namespace Hanoi.FrameLevels
open IntervalBound

private theorem gather_split (v e : Nat) (room : e ≤ tri (v+2)) :
    ∃ u k, u ≤ tri (v+1) ∧ k ≤ tri (v+2) ∧ tet (v+1)+e=tet v+u+k ∧
      frameFive (tet (v+1)+e)=2*frameFive (tet v+u)+frameFour k := by
  let u := min e (tri (v+1))
  let h := e-u
  have sum : e=u+h := by dsimp [u,h]; omega
  have small : u ≤ tri (v+1) := Nat.min_le_right ..
  have large : h ≤ v+2 := by rw [tri_succ (v+1)] at room; dsimp [h,u]; omega
  refine ⟨u,tri (v+1)+h,small,?_,?_,?_⟩
  · rw [tri_succ (v+1)]; omega
  · rw [tet]; omega
  · rw [five_level (v+1) e room,five_level v u small,four_level (v+1) h large,costFive,
      sum,Nat.mul_add,Nat.mul_add]
    have dbl : 2^(v+1)*u=2*(2^v*u) := by rw [Nat.pow_succ]; ac_rfl
    omega

private theorem overhead_step (v : Nat) :
    8*(v+1)*2^v + 2*((v+1)*2^(v+2)+1) ≤ 8*(v+2)*2^(v+1) := by
  have twice : 2*((v+1)*2^(v+2)) = 8*(v+1)*2^v := by
    rw [Nat.pow_succ 2 (v+1),Nat.pow_succ 2 v]
    change _ = (2*2*2)*(v+1)*2^v
    ac_rfl
  have next : 8*(v+2)*2^(v+1) = 2*(8*(v+1)*2^v)+8*2^(v+1) := by
    rw [show v+2=(v+1)+1 by omega,Nat.mul_add 8,Nat.mul_one,Nat.add_mul,Nat.pow_succ 2 v]
    congr 1; ac_rfl
  rw [next,Nat.mul_add 2 _ 1,twice]
  have := Nat.two_pow_pos (v+1)
  omega

/-- The upper bound F₅(q)+8(w+1)2^w is achieved by a legal path to
any target peg. Both representations of a level endpoint are allowed. -/
theorem prepare_three_pegs (w e : Nat) (room : e ≤ tri (w+1))
    (c : Board (tet w+e) 5) (empty : TwoEmpty c) (target : Fin 5) :
    Reach c (fun _ => target) (frameFive (tet w+e)+8*(w+1)*2^w) := by
  induction w generalizing e target with
  | zero =>
    change e ≤ 1 at room
    have general := frameFive_prepare (tet 0+e) (tet 0+e) c target (fun i hi => by have := i.isLt; omega)
    apply general.weaken
    rcases (show e=0 ∨ e=1 by omega) with rfl | rfl <;> simp [tet]
  | succ v ih =>
    obtain ⟨u,k,low,high,size,price⟩ := gather_split v e room
    have small := fun (b : Board (tet v+u) 5) (h : TwoEmpty b) (t : Fin 5) => ih u low b h t
    have gather := split_gather_five _ k _ _ small (frameFive_transfer (tet v+u))
    have cap := frameFour_mono high
    have top : frameFour (tri (v+2)) = (v+1)*2^(v+2)+1 := by
      simpa using (four_level (v+2) 0 (Nat.zero_le _)).trans (by simp [costFour_succ])
    rw [top] at cap
    have bound := overhead_step v
    revert c
    rw [price,size]
    intro c empty
    apply (gather c empty target).weaken
    change _ ≤ 2*frameFive (tet v+u)+frameFour k+8*(v+2)*2^(v+1)
    omega

end Hanoi.FrameLevels

end ModHanoiPreparation

section ModHanoiEssential

/-! Essential paths in the saturated case of the deficit estimate. -/
namespace Hanoi.Essential
open FrameLevels IntervalBound

variable {n p q w : Nat}

def Visits (ms : List (Move n p)) (d : Fin n) : Prop := ∃ m ∈ ms, m.1 = d

/-- A retained move uses its destination and the currently occupied
retained pegs. Pegs sharing a label may be used at different times. -/
def SeparatedSteps (f : Fin w → Fin n) (σ : Fin p → Fin q) :
    Board n p → List (Move n p) → Prop
  | _, [] => True
  | c, m::ms =>
    ((∃ i, m.1=f i) → ∀ a b, (a=m.2 ∨ ∃ j, a=c (f j)) →
      (b=m.2 ∨ ∃ j, b=c (f j)) → σ a=σ b → a=b) ∧
    SeparatedSteps f σ (place c m.1 m.2) ms

theorem replay_separated_counts (f : Fin w → Fin n) (order : ∀ i j, i < j → f i < f j)
    (σ : Fin p → Fin q)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (valid : SeparatedSteps f σ c ms) :
    ∃ path, LegalPath (σ ∘ c ∘ f) path ∧ run (σ ∘ c ∘ f) path = σ ∘ run c ms ∘ f ∧
      path.length ≤ ms.length ∧ ∀ i, movesOf [i] path=movesOf [f i] ms := by
  induction ms generalizing c with
  | nil => exact ⟨[], trivial, rfl, Nat.zero_le _, fun _ => rfl⟩
  | cons m ms ih =>
    obtain ⟨path,hl,he,hc,vis⟩ := ih _ legal.2 valid.2
    by_cases hit : ∃ i, m.1 = f i
    · obtain ⟨i,hi⟩ := hit
      have unique (j : Fin w) (eq : f j = f i) : j = i := by
        by_cases lt : i < j
        · have := order i j lt; omega
        by_cases gt : j < i
        · have := order j i gt; omega
        omega
      have inj := valid.1 ⟨i,hi⟩
      have update : σ ∘ place c m.1 m.2 ∘ f = place (σ ∘ c ∘ f) i (σ m.2) := by
        funext j
        by_cases hj : j = i
        · simp [hj,hi,place]
        · have ne : f j ≠ f i := fun h => hj (unique j h)
          simp [place,hi,hj,ne]
      have step : Legal (σ ∘ c ∘ f) (i,σ m.2) := by
        refine ⟨fun eq => legal.1.1 (hi ▸ inj _ _ (Or.inr ⟨i,rfl⟩) (Or.inl rfl) eq), ?_⟩
        intro j hj
        have clear := legal.1.2 (f j) (hi ▸ order j i hj)
        rw [hi] at clear
        exact ⟨fun eq => clear.1 (inj _ _ (Or.inr ⟨j,rfl⟩) (Or.inr ⟨i,rfl⟩) eq),
          fun eq => clear.2 (inj _ _ (Or.inr ⟨j,rfl⟩) (Or.inl rfl) eq)⟩
      rw [update] at hl he
      refine ⟨(i,σ m.2)::path,⟨step,hl⟩,he,Nat.succ_le_succ hc,?_⟩
      intro j
      have count := vis j
      by_cases eq : j=i
      · subst j; simpa [movesOf,List.countP_cons,hi] using count
      · have ne : f i ≠ f j := fun e => eq (unique j e.symm)
        simpa [movesOf,List.countP_cons,hi,ne,Ne.symm eq] using count
    · have update : σ ∘ place c m.1 m.2 ∘ f = σ ∘ c ∘ f := by
        funext i
        have ne : f i ≠ m.1 := fun e => hit ⟨i,e.symm⟩
        simp [place,ne]
      rw [update] at hl he
      refine ⟨path,hl,he,by simp; omega,?_⟩
      intro i
      have off : m.1 ≠ f i := fun e => hit ⟨i,e⟩
      simpa [movesOf,List.countP_cons,off] using vis i

/-- Constant restrictions on all occupied pegs suffice for the local
separation condition. -/
theorem replay_counts (f : Fin w → Fin n) (order : ∀ i j, i < j → f i < f j)
    (S : Fin p → Prop) (σ : Fin p → Fin q)
    (inj : ∀ a b, S a → S b → σ a = σ b → a = b)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (valid : Throughout (fun u => ∀ i, S (u (f i))) c ms) :
    ∃ path, LegalPath (σ ∘ c ∘ f) path ∧ run (σ ∘ c ∘ f) path = σ ∘ run c ms ∘ f ∧
      path.length ≤ ms.length ∧ ∀ i, movesOf [i] path=movesOf [f i] ms := by
  apply replay_separated_counts f order σ c ms legal
  clear legal
  induction ms generalizing c with
  | nil => trivial
  | cons m ms ih =>
    refine ⟨?_,ih _ valid.2⟩
    intro ⟨i,hi⟩
    have after : ∀ j, S (place c m.1 m.2 (f j)) := by
      cases ms with | nil => exact valid.2 | cons _ _ => exact valid.2.1
    have active (a) (ha : a=m.2 ∨ ∃ j, a=c (f j)) : S a := by
      rcases ha with rfl | ⟨j,rfl⟩
      · simpa [hi,place] using after i
      · exact valid.1 j
    exact fun a b ha hb => inj a b (active a ha) (active b hb)

theorem replay (f : Fin w → Fin n) (order : ∀ i j, i < j → f i < f j)
    (S : Fin p → Prop) (σ : Fin p → Fin q)
    (inj : ∀ a b, S a → S b → σ a = σ b → a = b)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (valid : Throughout (fun u => ∀ i, S (u (f i))) c ms) :
    ∃ path, LegalPath (σ ∘ c ∘ f) path ∧ run (σ ∘ c ∘ f) path = σ ∘ run c ms ∘ f ∧
      path.length ≤ ms.length ∧ ∀ i, Visits ms (f i) → Visits path i := by
  obtain ⟨xs,hl,he,len,counts⟩ := replay_counts f order S σ inj c ms legal valid
  refine ⟨xs,hl,he,len,fun i ⟨m,hm,eq⟩ => ?_⟩
  have pos : 0 < movesOf [f i] ms := List.countP_pos_iff.mpr ⟨m,hm,by simp [eq]⟩
  rw [←counts] at pos
  obtain ⟨a,ha,e⟩ := List.countP_pos_iff.mp pos
  exact ⟨a,ha,by simpa using e⟩

theorem everywhere (c : Board n p) (ms : List (Move n p)) {P : Board n p → Prop}
    (all : ∀ b, P b) : Throughout P c ms :=
  throughout_of_prefixes _ _ (fun _ _ _ => all _)

/-- At an arbitrary cut, a disk visited on either side can be reached by
walking from the cut in one direction. Only the chosen side is charged. -/
theorem walk_to_visit (c : Board n p) (left right : List (Move n p))
    (legal : LegalPath c (left++right)) (b : Fin n) (hit : Visits (left++right) b) :
    ∃ path, LegalPath (run c left) path ∧ Visits path b ∧ path.length ≤ left.length+right.length := by
  obtain ⟨a,ha,e⟩ := hit
  have ⟨hl,hr⟩ := (legalPath_append ..).mp legal
  rcases List.mem_append.mp ha with before | after
  · obtain ⟨back,hb,_,len,vis⟩ := path_backwards_with_visits c left hl
    exact ⟨back,hb,vis b ⟨a,before,e⟩,by omega⟩
  · exact ⟨right,hr,⟨a,after,e⟩,by omega⟩

/-- If the selected tower can be assembled at the cut, a visit of its
largest disk costs the evacuation plus the departure itself. -/
theorem tower_at_visit {v : Nat} (f : Fin (v+1) → Fin n) (order : ∀ i j, i < j → f i < f j)
    (c : Board n p) (left right : List (Move n p)) (legal : LegalPath c (left++right))
    (hit : Visits (left++right) (f (Fin.last v))) (P : Fin p) {B H : Nat}
    (prep : Reach (run c left ∘ f) (fun _ => P) B) (lower : TowerLowerBound (v+1) p H) :
    H+1 ≤ 2*(left.length+right.length+B) := by
  obtain ⟨path,hl,vis,hc⟩ := walk_to_visit c left right legal _ hit
  obtain ⟨ys,hy,_,cost,moved⟩ := replay f order (fun _ => True) id (fun _ _ _ _ e => e)
    _ path hl (everywhere _ _ (fun _ _ => trivial))
  obtain ⟨xs,hx,ex,nx⟩ := prep.back
  have ok : LegalPath (fun _ => P) (xs++ys) := (legalPath_append ..).mpr ⟨hx,ex ▸ hy⟩
  obtain ⟨a,ha,ea⟩ := moved (Fin.last v) vis
  obtain ⟨Q,l,ne,evac,k⟩ := first_departure_charged (Fin.last v) P _ ok
    ⟨a,List.mem_append_right _ ha,ea⟩ (fun _ => true) (by simp)
  have lb := tower_bound_at_evacuation ne evac lower
  simp at k
  omega


private theorem third_peg (P Q : Fin 3) (ne : P ≠ Q) :
    ∃ R, P ≠ R ∧ ∀ x, x ≠ P → x ≠ Q → x = R := by
  obtain ⟨R,rp,rq⟩ := spare_peg (by decide) P Q
  refine ⟨R,rp.symm,?_⟩
  intro x xp xq
  simp only [ne_eq,Fin.ext_iff] at *
  omega

theorem three_tower (k : Nat) : TowerLowerBound k 3 (2^k-1) := by
  induction k with
  | zero => intro _ _ _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    apply Classical.byContradiction
    intro bad
    obtain ⟨P,Q,ms,ne,short,lt⟩ := short_evacuation_of_tower_failure bad
    obtain ⟨R,pr,third⟩ := third_peg P Q ne
    have endEq : run (fun _ => P) ms = fun _ => R := by
      funext i; exact third _ (short.evacuated i).1 (short.evacuated i).2
    have := ih P R pr ms short.legal endEq
    have := Nat.two_pow_pos k
    rw [Nat.pow_succ] at lt
    omega

/-- The two largest moved disks force a three-peg transfer, even when
the path starts and ends in arbitrary configurations. -/
theorem three_essential (k : Nat) : EssentialLowerBound (k+2) 3 (2^k) := by
  intro c ms legal moved
  let b := Fin.last (k+1)
  obtain ⟨a,ha,hit⟩ := moved b
  obtain ⟨left,right,eq⟩ := List.append_of_mem ha
  subst ms
  have first := ((legalPath_append ..).mp legal).2.1
  obtain ⟨R,_,third⟩ := third_peg _ _ first.1
  have smallTower : run c left ∘ belowIndex b = fun _ => R := by
    funext i
    have lt : belowIndex b i < a.1 := by rw [hit]; exact i.isLt
    have clear := first.2 (belowIndex b i) lt
    exact third _ clear.1 clear.2
  have prep : Reach (run c left ∘ belowIndex b) (fun _ => R) 0 := smallTower ▸ Reach.refl _
  have cost := tower_at_visit (belowIndex b) (fun _ _ lt => lt) c left (a::right) legal
    (moved _) R prep (three_tower (k+1))
  have := Nat.two_pow_pos k
  simp only [Nat.pow_succ, List.length_append, List.length_cons] at cost ⊢
  omega

private theorem retained_size (L h y : Nat) (large : 4000 ≤ L)
    (big : h = 3*L^2/8) (outside : y ≤ tri (L+8)) :
    h+y+176*L ≤ L^2 := by
  have square := Nat.mul_le_mul_right L large
  simp only [tri,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one] at *
  omega

/-- Numerical comparison at the two adjacent levels. The preparation cost
cancels against the first term of the exact five-peg recurrence. -/
private theorem retained_cost (v w : Nat)
    (room : tet (v+1)+176*(v+3) ≤ w) :
    2*(21*2^(v+3)*(v+3)+(frameFive (tet v)+8*(v+1)*2^v)) < frameFive w+1 := by
  have support := five_support (v+1) w
  have mul := Nat.mul_le_mul_left (2^(v+1)) room
  have contact := five_level v 0 (Nat.zero_le _)
  simp only [Nat.add_zero,Nat.mul_zero] at contact
  rw [contact]
  change 2*(_ + (costFive v+_)) < _
  simp only [costFive, costFour_succ] at support
  have eq (x : Nat) : 2^(v+1)*x = 2*(2^v*x) := by rw [Nat.pow_succ]; ac_rfl
  rw [Nat.mul_add] at mul
  simp only [eq] at mul support
  have big : 2^v*(176*(v+3))=176*(2^v*(v+3)) := by ac_rfl
  have med : 21*2^(v+3)*(v+3)=168*(2^v*(v+3)) := by
    rw [Nat.pow_add]; change 21*(2^v*8)*(v+3)=(21*8)*(2^v*(v+3)); ac_rfl
  have tiny : 8*(v+1)*2^v=8*(2^v*(v+1)) := by ac_rfl
  have price : v*2^(v+1)=2*(2^v*v) := by rw [Nat.pow_succ]; ac_rfl
  rw [big] at mul
  rw [price] at support
  simp only [Nat.mul_add] at mul
  rw [med,tiny]
  simp only [Nat.mul_add,Nat.mul_one]
  omega


/-- Crowding at a large move follows by preparing the retained small tower
and following its largest disk in whichever direction it moves. -/
theorem outside_of_gather_budget {D B : Nat} (F : Nat → Nat) (x b : Fin n)
    (Y : Nat) (c : Board n p) (left right : List (Move n p)) (a : Move n p)
    (legal : LegalPath c (left++a::right)) (big : b ≤ a.1)
    (allMoved : ∀ i, Visits (left++a::right) i) (budget : (left++a::right).length ≤ D)
    (smaller : ∀ k, k < n → TowerLowerBound k p (F k)) (P : Fin p)
    (gather : ∀ u : Board (x.val+1) p, TwoEmpty u → Reach u (fun _ => P) B)
    (price : ∀ y, y ≤ Y → 0 < b.val-y ∧ 2*(D+B) < F (b.val-y)+1)
    (top : x < b) : Y < (outsideCandidates x b P (run c left)).length := by
  apply Classical.byContradiction
  intro few
  have ny := (outsideCandidates_spec x b P (run c left) []).2.1
  have step := ((legalPath_append ..).mp legal).2.1
  let small := throughBoard x (run c left)
  have empty : TwoEmpty small := ⟨_,_,step.1,fun i => step.2 ⟨i.val,by omega⟩ (by
    change i.val < a.1.val; have := i.isLt; omega)⟩
  obtain ⟨prep,hl,he,cost⟩ := gather small empty
  have kept := prepare_retained x b P _ prep hl he
  dsimp only at kept
  have ⟨positive,lt⟩ := price _ (ny ▸ Nat.le_of_not_gt few)
  generalize hw : b.val-countBelow b (largerOutside x b P (run c left)) = w at kept positive lt
  cases w with
  | zero => omega
  | succ w =>
    obtain ⟨f,ys,order,_,hy,ey,cy⟩ := kept
    have bound := tower_at_visit f order c left (a::right) legal (allMoved _) P
      (⟨ys,hy,ey,Nat.le_trans cy cost⟩ : Reach _ _ B)
      (smaller (w+1) (by have := b.isLt; omega))
    simp only [List.length_append] at budget
    omega

private theorem outside_of_retained_cost {v D : Nat} (x b : Fin n) (tiny : x.val+1 = tet v)
    (Y : Nat) (c : Board n 5) (left right : List (Move n 5)) (a : Move n 5)
    (legal : LegalPath c (left++a::right)) (big : b ≤ a.1)
    (allMoved : ∀ i, Visits (left++a::right) i) (budget : (left++a::right).length ≤ D)
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k)) (P : Fin 5)
    (price : ∀ y, y ≤ Y → 0 < b.val-y ∧
      2*(D+(frameFive (tet v)+8*(v+1)*2^v)) < frameFive (b.val-y)+1)
    (top : x < b) : Y < (outsideCandidates x b P (run c left)).length := by
  refine outside_of_gather_budget frameFive x b Y c left right a legal big allMoved budget
    (fun k hk => smaller k (Nat.le_of_lt hk)) P ?_ price top
  rw [tiny]
  exact fun u e => prepare_three_pegs v 0 (Nat.zero_le _) u e P

set_option maxRecDepth 4096 in
/-- At a large move the middle disks outside any chosen peg already
reach a four-peg level whose essential distance exceeds the whole budget. -/
theorem many_outside (v : Nat) (large : 4000 ≤ v+3) (level : tet (v+3) ≤ n)
    (x b : Fin n) (tiny : x.val+1 = tet v) (cut : n = b.val+3*(v+3)^2/8)
    (c : Board n 5) (left right : List (Move n 5)) (a : Move n 5)
    (legal : LegalPath c (left++a::right)) (big : b ≤ a.1)
    (allMoved : ∀ i, Visits (left++a::right) i)
    (budget : (left++a::right).length ≤ 21*2^(v+3)*(v+3))
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k)) (P : Fin 5) :
    tri (v+3+8) < (outsideCandidates x b P (run c left)).length := by
  apply outside_of_retained_cost (v := v) (D := 21*2^(v+3)*(v+3)) x b tiny _ c left right a legal big allMoved budget smaller P
  · intro y hy
    have size := retained_size (v+3) _ y large rfl hy
    have levels := two_level_difference (v+1)
    change tet (v+3) = tet (v+1)+(v+3)^2 at levels
    have room : tet (v+1)+176*(v+3) ≤ b.val-y := by omega
    exact ⟨by omega,retained_cost v _ room⟩
  · have levels : tet (v+3)=tet (v+1)+(v+3)^2 := two_level_difference (v+1)
    have := tet_mono (show v ≤ v+1 by omega)
    omega

private theorem four_price (L y : Nat) (many : tri (L+8) ≤ y) :
    21*2^L*L < (frameFour y+7)/4 := by
  have contact := four_level (L+8) 0 (Nat.zero_le _)
  simp only [Nat.add_zero,Nat.mul_zero] at contact
  have mono := frameFour_mono many
  rw [contact,costFour_succ (L+7),Nat.pow_add 2 (L+7) 1,Nat.pow_add 2 L 7] at mono
  have prod : (L+7)*(2^L*2^7*2^1)=256*(2^L*(L+7)) := by
    change (L+7)*(2^L*128*2)=(128*2)*(2^L*(L+7)); ac_rfl
  rw [prod] at mono
  have times : 21*2^L*L=21*(2^L*L) := by ac_rfl
  rw [times]
  simp only [Nat.mul_add] at mono
  omega


/-- A larger disk initially under a fixed disk cannot move. A larger
disk initially elsewhere stays away throughout the interval. -/
theorem barrier (s d : Fin n) (order : s < d) (c : Board n p)
    (ms : List (Move n p)) (legal : LegalPath c ms) (fixed : ¬ Visits ms s) :
    (c d = c s → ¬ Visits ms d) ∧ (c d ≠ c s → Throughout (fun u => u d ≠ c s) c ms) := by
  induction ms generalizing c with
  | nil => exact ⟨by simp [Visits],fun h => h⟩
  | cons m ms ih =>
    have ns : m.1 ≠ s := fun e => fixed ⟨_,List.mem_cons_self,e⟩
    have tail := ih _ legal.2 (fun ⟨a,ha,e⟩ => fixed ⟨a,List.mem_cons_of_mem _ ha,e⟩)
    have same : place c m.1 m.2 s = c s := by simp [place,Ne.symm ns]
    rw [same] at tail
    constructor
    · intro atPeg ⟨a,ha,eq⟩
      have nd : m.1 ≠ d := by
        intro e; exact (legal.1.2 s (e ▸ order)).1 (e ▸ atPeg.symm)
      have still : place c m.1 m.2 d = c s := by simp [place,Ne.symm nd,atPeg]
      rcases List.mem_cons.mp ha with rfl | ht
      · exact nd eq
      · exact tail.1 still ⟨a,ht,eq⟩
    · intro off
      refine ⟨off,tail.2 ?_⟩
      by_cases e : m.1 = d
      · simpa [place,e] using (legal.1.2 s (e ▸ order)).2.symm
      · simpa [place,Ne.symm e] using off

theorem throughout_all {ι : Type} {S : ι → Board n p → Prop} {c : Board n p}
    {ms : List (Move n p)} (h : ∀ i, Throughout (S i) c ms) : Throughout (fun u => ∀ i, S i u) c ms := by
  induction ms generalizing c with
  | nil => exact h
  | cons m ms ih => exact ⟨fun i => (h i).1,ih (fun i => (h i).2)⟩

private theorem throughout_and {A B : Board n p → Prop} {c : Board n p}
    {ms : List (Move n p)} (a : Throughout A c ms) (b : Throughout B c ms) :
    Throughout (fun u => A u ∧ B u) c ms := by
  induction ms generalizing c with
  | nil => exact ⟨a,b⟩
  | cons _ _ ih => exact ⟨⟨a.1,b.1⟩,ih a.2 b.2⟩

theorem order_get (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·)) :
    ∀ i j, i < j → ds.get i < ds.get j :=
  fun i j h => List.pairwise_iff_getElem.mp sorted _ _ i.isLt j.isLt h

/-- Every visited larger disk avoids the peg of a stationary smaller disk. -/
theorem behind_fixed {a G : Nat} (s : Fin n) (ds : List (Fin n))
    (sorted : ds.Pairwise (· < ·)) (larger : ∀ d ∈ ds, s < d)
    (c : Board n (p+2)) (ms : List (Move n (p+2))) (legal : LegalPath c ms)
    (fixed : ¬ Visits ms s) (vis : ∀ d ∈ ds, Visits ms d)
    (bound : EssentialLowerBound a (p+1) G) (many : a ≤ ds.length) : G ≤ ms.length := by
  have off (i : Fin ds.length) := barrier s (ds.get i) (larger _ (List.get_mem _ i)) c ms legal fixed
  have all := throughout_all (fun i => (off i).2 (fun eq => (off i).1 eq (vis _ (List.get_mem _ i))))
  obtain ⟨ys,hy,_,cost,moved⟩ := replay ds.get (order_get ds sorted) (· ≠ c s)
    (omitPeg (c s)) (fun _ _ => omit_inj) c ms legal all
  exact Nat.le_trans (bound.mono many _ ys hy (fun i => moved i (vis _ (List.get_mem _ i)))) cost

private theorem stationary_outside (x b s : Fin n) (low : s ≤ x) (c : Board n 5)
    (ms : List (Move n 5)) (legal : LegalPath c ms) (fixed : ¬ Visits ms s) {L : Nat}
    (many : tri (L+8) < (outsideCandidates x b (c s) c).length)
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (budget : ms.length ≤ 21*2^L*L) :
    ∃ d, d < b ∧ c d ≠ c s ∧ ¬ Visits ms d := by
  let ds := outsideCandidates x b (c s) c
  have mem (d : Fin n) (hd : d ∈ ds) := of_decide_eq_true
    (((outsideCandidates_spec x b (c s) c []).2.2.1 d).mp hd)
  have sorted : ds.Pairwise (· < ·) := by
    apply List.Pairwise.filter
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt; simpa [belowIndex,Fin.lt_def] using lt
  by_cases all : ∀ d ∈ ds, Visits ms d
  · have base : 3 ≤ tri (L+8) := by
      have h := tri_mono (show 8 ≤ L+8 by omega); exact Nat.le_trans (by decide : 3 ≤ tri 8) h
    have price := four_price L ds.length (Nat.le_of_lt many)
    have charge := behind_fixed s ds sorted (fun d hd => by have := (mem d hd).1; omega)
      c ms legal fixed all (four ds.length (by dsimp [ds]; omega)) (Nat.le_refl _)
    omega
  · obtain ⟨d,no⟩ := Classical.not_forall.mp all
    by_cases hd : d ∈ ds
    · exact ⟨d,(mem d hd).2.1,(mem d hd).2.2,fun moved => no (fun _ => moved)⟩
    · exact False.elim (no (fun h => False.elim (hd h)))

private theorem short_three (L k : Nat) (large : 4000 ≤ L)
    (cost : 2^k ≤ 21*2^L*L) : k+2 ≤ L+L/10 := by
  have grows (i : Nat) (lo : 16 ≤ i) : 256*(i+1) ≤ 2^i := by
    induction lo with
    | refl => decide
    | step _ ih => rw [Nat.pow_succ]; omega
  apply Nat.le_of_not_gt
  intro high
  let i := L/10-2
  have wide := grows i (by dsimp [i]; omega)
  have gt : 21*L < 2^i := by dsimp [i] at *; omega
  have bigger := Nat.mul_lt_mul_of_pos_left gt (Nat.two_pow_pos L)
  rw [← Nat.pow_add] at bigger
  have mono := Nat.pow_le_pow_right (by decide : 0 < 2) (show L+i ≤ k by dsimp [i]; omega)
  have eq : 2^L*(21*L)=21*2^L*L := by ac_rfl
  omega

/-- Two stationary disks on distinct pegs give a reduced-peg essential
path for every sorted set of larger disks visited in this interval. -/
theorem behind_two_fixed {G : Nat} (s d : Fin n)
    (c : Board n (p+3)) (ms : List (Move n (p+3))) (legal : LegalPath c ms)
    (sf : ¬ Visits ms s) (df : ¬ Visits ms d) (different : c d ≠ c s)
    (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·)) (above : ∀ i ∈ ds, s < i ∧ d < i)
    (vis : ∀ i ∈ ds, Visits ms i) (lower : EssentialLowerBound ds.length (p+1) G) :
    G ≤ ms.length := by
  let P := c s
  let Q := c d
  let σ := fun a => omitPeg (omitPeg P Q) (omitPeg P a)
  have off (z : Fin n) (fixed : ¬ Visits ms z) (i : Fin ds.length) (lt : z < ds.get i) :=
    (barrier z (ds.get i) lt c ms legal fixed).2
      (fun eq => (barrier z (ds.get i) lt c ms legal fixed).1 eq (vis _ (List.get_mem _ i)))
  obtain ⟨ys,hy,_,cost,moved⟩ := replay ds.get (order_get ds sorted) (fun a => a ≠ P ∧ a ≠ Q)
    σ (by
      intro a b ha hb eq
      apply omit_inj ha.1 hb.1
      exact omit_inj (fun e => ha.2 (omit_inj ha.1 different e))
        (fun e => hb.2 (omit_inj hb.1 different e)) eq) c ms legal
    (throughout_all (fun i => throughout_and (off s sf i (above _ (List.get_mem _ i)).1)
      (off d df i (above _ (List.get_mem _ i)).2)))
  exact Nat.le_trans (lower _ ys hy (fun i => moved i (vis _ (List.get_mem _ i)))) cost

private theorem few_with_two_fixed (L : Nat) (large : 4000 ≤ L) (s d : Fin n)
    (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms)
    (sf : ¬ Visits ms s) (df : ¬ Visits ms d) (different : c d ≠ c s)
    (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·)) (above : ∀ i ∈ ds, s < i ∧ d < i)
    (vis : ∀ i ∈ ds, Visits ms i) (budget : ms.length ≤ 21*2^L*L) :
    ds.length ≤ L+L/10 := by
  have lower (m : Nat) (pos : 2 ≤ m) : EssentialLowerBound m 3 (2^(m-2)) := by
    cases m with
    | zero => omega
    | succ m => cases m with
      | zero => omega
      | succ k => exact three_essential k
  by_cases short : ds.length < 2
  · omega
  · have h := behind_two_fixed s d c ms legal sf df different ds sorted above vis (lower _ (by omega))
    have lim := short_three L (ds.length-2) large (Nat.le_trans h budget)
    omega


private def Crowded (L : Nat) (x b : Fin n) (u : Board n 5) (a : Move n 5) :=
  b ≤ a.1 → ∀ P, tri (L+8) < (outsideCandidates x b P u).length

private theorem steps_from_splits {T : Board n p → Move n p → Prop} (c : Board n p)
    (ms : List (Move n p)) (h : ∀ left a right, ms=left++a::right → T (run c left) a) :
    EveryStep T c ms := by
  induction ms generalizing c with
  | nil => trivial
  | cons m ms ih =>
    exact ⟨h [] m ms rfl,ih _ (fun left a right e => h (m::left) a right (by simp [e]))⟩

private theorem steps_append {T : Board n p → Move n p → Prop} (c : Board n p)
    (xs ys : List (Move n p)) (h : EveryStep T c (xs++ys)) :
    EveryStep T c xs ∧ EveryStep T (run c xs) ys := by
  induction xs generalizing c with
  | nil => exact ⟨trivial,h⟩
  | cons m ms ih =>
    have ⟨a,b⟩ := ih _ h.2
    exact ⟨⟨h.1,a⟩,b⟩

private theorem one_block {L : Nat} (large : 4000 ≤ L) (s x b : Fin n) (tiny : s ≤ x)
    (xb : x < b) (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms)
    (fixed : ¬ Visits ms s) (crowd : EveryStep (Crowded L x b) c ms)
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·)) (above : ∀ i ∈ ds, b ≤ i)
    (vis : ∀ i ∈ ds, Visits ms i) (budget : ms.length ≤ 21*2^L*L) :
    ds.length ≤ L+L/10 := by
  induction ms generalizing c with
  | nil => cases ds with
    | nil => exact Nat.zero_le _
    | cons d ds => simpa [Visits] using vis d List.mem_cons_self
  | cons m ms ih =>
    by_cases big : b ≤ m.1
    · obtain ⟨d,lt,off,df⟩ := stationary_outside x b s tiny c (m::ms) legal fixed
        (crowd.1 big _) four budget
      exact few_with_two_fixed L large s d _ _ legal fixed df off ds sorted
        (fun i hi => by have := above i hi; exact ⟨by omega,by omega⟩) vis budget
    · apply ih (place c m.1 m.2) legal.2
        (fun ⟨a,ha,e⟩ => fixed ⟨a,List.mem_cons_of_mem _ ha,e⟩) crowd.2
      · intro i hi
        obtain ⟨a,ha,eq⟩ := vis i hi
        rcases List.mem_cons.mp ha with rfl | ht
        · exact False.elim (big (eq ▸ above i hi))
        · exact ⟨a,ht,eq⟩
      · simp only [List.length_cons] at budget; omega

private theorem fixed_in_block (x : Fin n) {G : Nat} (bound : EssentialLowerBound (x.val+1) 5 (G+1))
    (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms) (short : ms.length ≤ G) :
    ∃ s, s ≤ x ∧ ¬ Visits ms s := by
  let f : Fin (x.val+1) → Fin n := fun i => ⟨i.val,by have := i.isLt; omega⟩
  by_cases all : ∀ i, Visits ms (f i)
  · obtain ⟨ys,hy,_,cost,vis⟩ := replay f (fun _ _ lt => lt) (fun _ => True) id
      (fun _ _ _ _ e => e) c ms legal (everywhere _ _ (fun _ _ => trivial))
    have := bound _ ys hy (fun i => vis i (all i))
    omega
  · obtain ⟨i,no⟩ := Classical.not_forall.mp all
    exact ⟨f i,show i.val ≤ x.val by have := i.isLt; omega,no⟩

/-- Split into at most M blocks of G moves. In each block some tiny disk
is stationary. Charge a disk that moves in both halves only to the first. -/
private theorem count_blocks (L : Nat) (large : 4000 ≤ L) (x b : Fin n) (xb : x < b)
    (G : Nat) (bound : EssentialLowerBound (x.val+1) 5 (G+1))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (M : Nat) (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms)
    (crowd : EveryStep (Crowded L x b) c ms) (budget : min ms.length G ≤ 21*2^L*L)
    (fits : ms.length ≤ M*G) (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (above : ∀ i ∈ ds, b ≤ i) (vis : ∀ i ∈ ds, Visits ms i) :
    ds.length ≤ M*(L+L/10) := by
  classical
  induction M generalizing c ms ds with
  | zero =>
    have eq : ms=[] := List.length_eq_zero_iff.mp (by simpa using fits)
    subst ms
    cases ds with
    | nil => simp
    | cons d ds => simpa [Visits] using vis d List.mem_cons_self
  | succ M ih =>
    let left := ms.take G
    let right := ms.drop G
    have eq : left++right=ms := List.take_append_drop ..
    have ⟨hl,hr⟩ := (legalPath_append ..).mp (eq ▸ legal)
    have ⟨cl,cr⟩ := steps_append c left right (eq ▸ crowd)
    have len := congrArg List.length eq
    simp only [List.length_append] at len
    have short : left.length ≤ G := by simp [left,Nat.min_le_left]
    obtain ⟨s,low,fixed⟩ := fixed_in_block x bound c left hl short
    let hit := fun i : Fin n => decide (Visits left i)
    have front := one_block large s x b low xb c left hl fixed cl four (ds.filter hit)
      (sorted.filter _) (fun i hi => above i (List.mem_filter.mp hi).1)
      (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2) (by omega)
    have rest : right.length ≤ M*G := by
      simp only [right,List.length_drop]; rw [Nat.succ_mul] at fits; omega
    have back := ih (run c left) right hr cr (by omega) rest (ds.filter (fun i => !hit i))
      (sorted.filter _) (fun i hi => above i (List.mem_filter.mp hi).1) (by
        intro i hi
        obtain ⟨mem,miss⟩ := List.mem_filter.mp hi
        have no : ¬ Visits left i := by simpa [hit] using miss
        obtain ⟨a,ha,e⟩ := vis i mem
        rw [← eq] at ha
        rcases List.mem_append.mp ha with l | r
        · exact False.elim (no ⟨a,l,e⟩)
        · exact ⟨a,r,e⟩)
    have part := List.length_eq_countP_add_countP hit (l := ds)
    simp only [List.countP_eq_length_filter] at part
    have flip : (fun a => decide (¬ hit a = true)) = (fun a => !hit a) := by
      funext a; cases hit a <;> rfl
    rw [flip] at part
    rw [Nat.succ_mul]; omega

private theorem count_large (L n t h G M : Nat) (large : 4000 ≤ L)
    (tp : 0 < t) (hp : 0 < h) (room : h+t ≤ n)
    (bound : EssentialLowerBound t 5 (G+1))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms) (allMoved : ∀ i, Visits ms i)
    (blockBudget : min ms.length G ≤ 21*2^L*L) (fits : ms.length ≤ M*G)
    (crowd : ∀ x b : Fin n, x.val+1=t → n=b.val+h → x < b → EveryStep (Crowded L x b) c ms) :
    h ≤ M*(L+L/10) := by
  let b : Fin n := ⟨n-h,by omega⟩
  let x : Fin n := ⟨t-1,by omega⟩
  have cut : n = b.val+h := by dsimp [b]; omega
  have tiny : x.val+1 = t := by dsimp [x]; omega
  have xb : x < b := by change t-1 < n-h; omega
  let f : Fin h → Fin n := fun i => ⟨b.val+i.val,by have := i.isLt; omega⟩
  let ds := (List.finRange h).map f
  have sorted : ds.Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt; simpa [ds,f,Fin.lt_def] using lt
  have all := count_blocks _ large x b xb G (tiny ▸ bound) four M c ms legal (crowd x b tiny cut xb) blockBudget fits ds sorted
    (fun i hi => by obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi; change b.val ≤ b.val+j.val; omega)
    (fun i _ => allMoved i)
  simpa [ds] using all



/-- Concrete path form of the large-disk count used at both levels. -/
theorem phase_count (v n G M : Nat) (large : 4000 ≤ v+3) (level : tet (v+3) ≤ n)
    (bound : EssentialLowerBound (tet v) 5 (G+1))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k))
    (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms) (allMoved : ∀ i, Visits ms i)
    (budget : ms.length ≤ 21*2^(v+3)*(v+3)) (fits : ms.length ≤ M*G) :
    3*(v+3)^2/8 ≤ M*((v+3)+(v+3)/10) := by
  let h := 3*(v+3)^2/8
  have diff : tet (v+3)=tet (v+1)+(v+3)^2 := two_level_difference (v+1)
  have low := tet_mono (show v ≤ v+1 by omega)
  have pos := tet_mono (show 1 ≤ v by omega)
  change 1 ≤ tet v at pos
  have sq := Nat.mul_le_mul_right (v+3) large
  have room : h+tet v ≤ n := by dsimp [h]; omega
  have hp : 0 < h := by dsimp [h]; rw [Nat.pow_two]; omega
  apply count_large (v+3) n (tet v) h G M large pos hp room bound four c ms legal allMoved
    (Nat.le_trans (Nat.min_le_left ..) budget) fits
  intro x b tiny cut _
  apply steps_from_splits
  intro left a right e big P
  subst ms
  exact many_outside v large level x b tiny cut c left right a legal big allMoved budget smaller P

/-- Count the largest h disks in blocks of G moves using a supplied
lower bound on the cost of a retained tower at every large move. -/
theorem phase_count_of_cost (L v n h D G M : Nat) (large : 4000 ≤ L)
    (tp : 0 < tet v) (hp : 0 < h) (room : h+tet v ≤ n)
    (price : ∀ y, y ≤ tri (L+8) → 0 < n-h-y ∧
      2*(D+(frameFive (tet v)+8*(v+1)*2^v)) < frameFive (n-h-y)+1)
    (smallBlocks : G ≤ 21*2^L*L) (bound : EssentialLowerBound (tet v) 5 (G+1))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k))
    (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms) (allMoved : ∀ i, Visits ms i)
    (budget : ms.length ≤ D) (fits : ms.length ≤ M*G) : h ≤ M*(L+L/10) := by
  apply count_large L n (tet v) h G M large tp hp room bound four c ms legal allMoved
    (Nat.le_trans (Nat.min_le_right ..) smallBlocks) fits
  intro x b tiny cut top
  apply steps_from_splits
  intro left a right e big P
  subst ms
  apply outside_of_retained_cost x b tiny _ c left right a legal big allMoved budget smaller P _ top
  rwa [show b.val=n-h by omega]


private theorem excess_disks (L : Nat) (large : 4050 ≤ L) :
    1366*(L+L/10) < 3*L^2/8 := by
  have square := Nat.mul_le_mul_right L large
  rw [Nat.pow_two]; omega

/-- The saturated-case bootstrap. Only the four-peg essential bound, the
five-peg seed six levels below L, and tower induction through n are inputs. -/
theorem two_stage_essential (L n : Nat) (large : 4053 ≤ L) (level : tet L ≤ n)
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (seed : EssentialLowerBound (tet (L-6)) 5 ((L-7)*2^(L-12))) :
    EssentialLowerBound n 5 (21*2^L*L+1) := by
  let v := L-6
  have lv : L=v+6 := by dsimp [v]; omega
  have vg : 4047 ≤ v := by omega
  let a := 2^(v-6)
  let G := (v-1)*a-1
  have ap : 0 < a := Nat.two_pow_pos _
  have positive := Nat.mul_pos (show 0 < v-1 by omega) ap
  have seed' : EssentialLowerBound (tet v) 5 (G+1) := by
    have eq : G+1=(L-7)*2^(L-12) := by
      rw [show L-7=v-1 by omega,show L-12=v-6 by omega]
      change (v-1)*a-1+1=(v-1)*a
      omega
    rwa [eq]
  have middleLevel : tet (v+3) ≤ n := Nat.le_trans (tet_mono (by omega)) level
  let S := 2^v*(v+3)
  have mid : EssentialLowerBound (tet (v+3)) 5 (S+1) := by
    intro c ms legal hit
    apply Nat.le_of_not_gt
    intro short
    have fit : S ≤ 66*G := by
      have pv : 2^v=a*64 := by
        calc
          2^v = 2^((v-6)+6) := by rw [show v-6+6=v by omega]
          _ = _ := Nat.pow_add ..
      have factor : 64*(v+3)+66 ≤ 66*(v-1) := by omega
      have mul := Nat.mul_le_mul_right a factor
      have finish : S = (64*(v+3))*a := by dsimp [S]; rw [pv]; ac_rfl
      rw [finish]
      dsimp [G]
      rw [Nat.add_mul] at mul
      rw [Nat.mul_assoc 66 (v-1)] at mul
      omega
    have budget : S ≤ 21*2^(v+3)*(v+3) := by
      have growth := Nat.pow_le_pow_right (by decide : 0 < 2) (show v ≤ v+3 by omega)
      exact Nat.mul_le_mul_right _ (show 2^v ≤ 21*2^(v+3) by omega)
    have count := phase_count v (tet (v+3)) G 66 (by omega) (Nat.le_refl _) seed' four
      (fun k hk => smaller k (Nat.le_trans hk middleLevel)) c ms legal hit (by omega) (by omega)
    have tooMany := excess_disks (v+3) (by omega)
    omega
  intro c ms legal hit
  apply Nat.le_of_not_gt
  intro short
  have fit : 21*2^L*L ≤ 1366*S := by
    have coeff : 1344*(v+6) ≤ 1366*(v+3) := by omega
    have mul := Nat.mul_le_mul_right (2^v) coeff
    calc
      21*2^L*L = (1344*(v+6))*2^v := by
        rw [lv,Nat.pow_add]; change 21*(2^v*64)*(v+6)=((21*64)*(v+6))*2^v; ac_rfl
      _ ≤ (1366*(v+3))*2^v := mul
      _ = 1366*S := by dsimp [S]; ac_rfl
  have l' : v+3+3=L := by omega
  have count := phase_count (v+3) n S 1366 (by omega) (l' ▸ level) mid four smaller
    c ms legal hit (l' ▸ (show ms.length ≤ 21*2^L*L by omega)) (by omega)
  rw [l'] at count
  have tooMany := excess_disks L (by omega)
  omega

/-- The first-departure tail in an evacuation must spend more than the
saturated-case budget on the smaller disks alone. -/
theorem after_departure_exceeds_budget (L : Nat) (large : 4096 ≤ L) (src dst : Fin 5)
    (b : Fin n) (level : tet L ≤ b.val)
    (smaller : ∀ k, k ≤ b.val → TowerLowerBound k 5 (frameFive k))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (seed : EssentialLowerBound (tet (L-6)) 5 ((L-7)*2^(L-12)))
    (xs ys : List (Move n 5)) (first : ∀ m ∈ xs, m.1 ≠ b)
    (legal : LegalPath (fun _ => src) (xs++(b,dst)::ys))
    (bottom : ∀ i, ∃ d, b ≤ d ∧
      run (fun _ => src) (xs++(b,dst)::ys) d = run (fun _ => src) (xs++(b,dst)::ys) i) :
    21*2^L*L < (belowMoves b ys).length :=
  after_departure_lower_bound src dst b xs ys _ (two_stage_essential L _ (by omega) level smaller four seed)
    first legal bottom


/-- Once k < 20 L, the first-departure argument excludes the short
evacuation itself. Here n counts the disks being evacuated, hence the
corresponding full transfer has n+1 disks and k=n-(b.val+1). -/
theorem few_large_evacuation (L : Nat) (large : 4096 ≤ L) (b : Fin n)
    (level : tet L ≤ b.val) (endLevel : b.val < tet (L+1)) (few : n-(b.val+1) < 20*L)
    (smaller : ∀ k, k ≤ b.val+1 → TowerLowerBound k 5 (frameFive k))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (seed : EssentialLowerBound (tet (L-6)) 5 ((L-7)*2^(L-12)))
    (src : Fin 5) (ms : List (Move n 5)) (legal : LegalPath (fun _ => src) ms)
    (cleared : run (fun _ => src) ms b ≠ src)
    (bottom : ∀ i, ∃ d, b ≤ d ∧ run (fun _ => src) ms d = run (fun _ => src) ms i) :
    frameFive (n+1) ≤ 2*ms.length+1 := by
  have visits : Visits ms b := by
    apply Classical.byContradiction
    intro no
    exact cleared (run_stationary _ b ms (fun a ha e => no ⟨a,ha,e⟩))
  obtain ⟨xs,dst,ys,rfl,first⟩ := first_disk_move b ms visits
  have tail := after_departure_exceeds_budget L large src dst b level
    (fun k hk => smaller k (by omega)) four seed xs ys first legal bottom
  have tailLen := belowMoves_length_le b ys
  have start := (legalPath_append ..).mp legal
  have before : LegalPath (fun _ => src) (xs++[(b,dst)]) :=
    (legalPath_append ..).mpr ⟨start.1,start.2.1,trivial⟩
  obtain ⟨Q,l,ne,path,cost⟩ := first_departure_charged b src _ before
    ⟨(b,dst),by simp,rfl⟩ (fun _ => true) (by simp)
  have tower := tower_bound_at_evacuation ne path (smaller (b.val+1) (Nat.le_refl _))
  simp at cost
  have k : n-b.val ≤ 20*L := by have := b.isLt; omega
  have width : 20*L ≤ tri (L+2) := by
    have := Nat.mul_le_mul_right L large
    simp only [tri,Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega
  have last : n+1 ≤ tet (L+2) := by change n+1 ≤ tet (L+1)+tri (L+2); omega
  have slope (j : Nat) (lo : tet j ≤ n+1) (hi : n+1 ≤ tet (j+1)) :
      frameFive (n+1) ≤ frameFive (b.val+1)+2^j*(n-b.val) := by
    change n+1 ≤ tet j+tri (j+1) at hi
    have s := five_slope (j := j) (r := n+1) (e := n+1-tet j) (y := n-b.val)
      (by omega) (by omega) (by omega)
    rwa [show n+1-(n-b.val)=b.val+1 by have := b.isLt; omega] at s
  have frame : frameFive (n+1) ≤ frameFive (b.val+1)+2^(L+1)*(n-b.val) := by
    by_cases next : tet (L+1) ≤ n+1
    · exact slope (L+1) next last
    · have s := slope L (by have := b.isLt; omega) (by omega)
      have grow := Nat.mul_le_mul_right (n-b.val)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ L))
      exact Nat.le_trans s (Nat.add_le_add_left grow _)
  have allowance := Nat.mul_le_mul_left (2^(L+1)) k
  have eq : 2^(L+1)*(20*L)=40*(2^L*L) := by
    rw [Nat.pow_succ]; change (2^L*2)*(20*L)=(2*20)*(2^L*L); ac_rfl
  rw [eq] at allowance
  rw [Nat.mul_assoc 21] at tail
  simp only [List.length_append,List.length_cons]
  omega

end Hanoi.Essential

end ModHanoiEssential
