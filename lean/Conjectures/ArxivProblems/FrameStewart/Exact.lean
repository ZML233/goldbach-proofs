import Conjectures.ArxivProblems.FrameStewart.ReplayRoute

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

section ModHanoiIntervalWalk

/-! Project one disk out of a word of peg pairs. The transparent steps are the
remaining word. Walk can be cut either before or after projection. -/
namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}

def Free (x : Fin p) (A : Request p) := ∀ M ∈ A, ¬ M x

theorem Free.append (h : Free x A) (g : Free x B) : Free x (A++B) := by
  intro M m
  exact (List.mem_append.mp m).elim (h M) (g M)

inductive Walk : Fin p → Request p → Request p → Fin p → Prop
  | nil (x : Fin p) : Walk x [] [] x
  | see {x y : Fin p} {A B : Request p} {M : Mask p} (clear : ¬ M x) (rest : Walk x A B y) :
      Walk x (M::A) (M::B) y
  | go {x z y : Fin p} {A B : Request p} (ne : x ≠ z) (rest : Walk z A B y) :
      Walk x (ends x z::A) B y

namespace Walk

theorem append (h : Walk x A B y) (g : Walk y U V z) :
    Walk x (A++U) (B++V) z := by
  induction h with
  | nil => exact g
  | see ok _ ih => exact .see ok (ih g)
  | go ne _ ih => exact .go ne (ih g)

theorem rev (h : Walk x A B y) : Walk y A.reverse B.reverse x := by
  induction h with
  | nil => exact .nil _
  | see ok _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.append (.see ok (.nil _))
  | @go a b _ _ _ ne _ ih =>
    have eq : ends a b = ends b a := by funext i; simp [ends,or_comm]
    rw [List.reverse_cons,eq]
    simpa using ih.append (.go ne.symm (.nil _))

theorem sub (h : Walk x A B y) : B.Sublist A := by
  induction h with
  | nil => exact .refl _
  | see _ _ ih => exact ih.cons_cons _
  | go _ _ ih => exact ih.cons _

theorem size (h : Walk x A B y) : B.length ≤ A.length := h.sub.length_le

theorem fixed (h : Walk x A B y) (eq : B.length = A.length) :
    x = y ∧ B = A ∧ Free x A := by
  induction h with
  | nil => exact ⟨rfl,rfl,by simp [Free]⟩
  | see ok _ ih =>
    obtain ⟨rfl,rfl,f⟩ := ih (by simpa using eq)
    exact ⟨rfl,rfl,by simpa [Free] using And.intro ok f⟩
  | go _ h _ =>
    have := h.size
    simp only [List.length_cons] at eq
    omega

theorem untouched (h : Walk x A B y) (free : Free x A) : x = y ∧ B = A := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | see _ _ ih =>
    obtain ⟨rfl,rfl⟩ := ih (fun M hm => free M (List.mem_cons_of_mem _ hm))
    exact ⟨rfl,rfl⟩
  | go _ _ _ => exact False.elim (free _ List.mem_cons_self (.inl rfl))

theorem cut (h : Walk x (A++B) U y) :
    ∃ z X Y, U = X++Y ∧ Walk x A X z ∧ Walk z B Y y := by
  induction A generalizing x U with
  | nil => exact ⟨_,[],_,rfl,.nil _,h⟩
  | cons m A ih =>
    rw [List.cons_append] at h
    cases h with
    | see ok g =>
      obtain ⟨z,X,Y,rfl,l,r⟩ := ih g
      exact ⟨z,m::X,Y,rfl,.see ok l,r⟩
    | go ne g =>
      obtain ⟨z,X,Y,rfl,l,r⟩ := ih g
      exact ⟨z,X,Y,rfl,.go ne l,r⟩

theorem first (h : Walk x A B y) (lt : B.length < A.length) :
    ∃ P z Q V, A = P ++ ends x z :: Q ∧ B = P ++ V ∧ Free x P ∧ x ≠ z ∧ Walk z Q V y := by
  induction h with
  | nil => simp at lt
  | @see _ _ _ _ m ok _ ih =>
    obtain ⟨P,z,Q,V,rfl,rfl,f,n,g⟩ := ih (by simpa using lt)
    refine ⟨m::P,z,Q,V,rfl,rfl,?_,n,g⟩
    exact (List.forall_mem_cons.mpr ⟨ok,f⟩)
  | go ne h _ => exact ⟨[],_,_,_,rfl,rfl,by simp [Free],ne,h⟩

theorem idle (f : Free x A) : Walk x A A x := by
  induction A with
  | nil => exact .nil _
  | cons m A ih =>
    exact .see (f _ List.mem_cons_self)
      (ih fun M hm => f _ (List.mem_cons_of_mem _ hm))

/-- A surviving letter is observed, with the same disk location on both sides. -/
theorem kept (h : Walk x W (P++M::Q) y) :
    ∃ a A B, W = A++M::B ∧ Walk x A P a ∧ ¬ M a ∧ Walk a B Q y := by
  generalize eq : P++M::Q = Z at h
  induction h generalizing P with
  | nil => simp at eq
  | @see _ _ _ _ m ok g ih =>
    cases P with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      rcases eq with ⟨rfl,rfl⟩
      exact ⟨_,[],_,rfl,.nil _,ok,g⟩
    | cons p ps =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,ep⟩ := eq
      obtain ⟨a,A,B,rfl,l,f,r⟩ := ih ep
      exact ⟨a,p::A,B,rfl,.see ok l,f,r⟩
  | @go x z _ _ _ ne _ ih =>
    obtain ⟨a,A,B,rfl,l,f,r⟩ := ih eq
    exact ⟨a,ends x z::A,B,rfl,.go ne l,f,r⟩

theorem read (h : Walk x A B y) :
    ∃ xs : List (Move 1 p), Reads (fun _ => x) xs B A ∧ run (fun _ => x) xs = (fun _ => y) ∧
      A.length = B.length + xs.length := by
  induction h with
  | nil => exact ⟨[],.done _,rfl,rfl⟩
  | see ok _ ih =>
    obtain ⟨xs,h,e,l⟩ := ih
    exact ⟨xs,.see (fun _ => ok) h,e,by simp [l,Nat.succ_add]⟩
  | @go a z y A B ne _ ih =>
    obtain ⟨xs,h,e,l⟩ := ih
    have put : place (fun _ : Fin 1 => a) 0 z = (fun _ => z) := by
      funext i; simp [place,show i=0 by omega]
    refine ⟨(0,z)::xs,.move ⟨ne,fun i lt => by omega⟩ (by rwa [put]),?_,?_⟩
    · simpa only [run,put] using e
    · simp [l,Nat.add_assoc]

/-- Project the smallest disk, preserving the actual pairs used by larger disks. -/
theorem of_reads {c : Board 1 p} {xs : List (Move 1 p)}
    (rd : Reads c xs B A) : Walk (c 0) A B (run c xs 0) := by
  induction rd with
  | done => exact .nil _
  | see f _ ih => exact .see (f _) ih
  | @move c xs W U i b leg _ ih =>
    have h : i = 0 := by omega
    subst i
    rw [show place c 0 b 0 = b by simp [place]] at ih
    exact .go leg.1 ih

theorem collect (h : Walk x A B y) (lt : B.length < A.length)
    (start : ¬ D x) (bound : Limit t D A b) :
    Limit t D B (b - ((2^t : Nat) : Int) + (A.length : Int) - B.length) := by
  obtain ⟨xs,rd,_,len⟩ := h.read
  have all : ∀ i, Visits xs i := by
    cases xs with
    | nil => simp at len; omega
    | cons m xs => exact fun i => ⟨_,List.mem_cons_self,by omega⟩
  have pay := split_limit bound rd (.refl _) (fun _ => start) all
  rw [Nat.mul_one] at pay
  rw [show b - ((2^t : Nat) : Int) + (A.length : Int) - B.length =
    b - ((2^t : Nat) : Int) + xs.length by omega]
  exact pay

end Walk
end Hanoi.Replay.AllPegWitness

end ModHanoiIntervalWalk

section ModHanoiIntervalWindow

/-! A window of possible cuts in a real word. Through a letter the two
bounds must add up to u. Between letters, one unit of slack is allowed. -/
namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}
variable {g h : Int} {i j : Fin p}

def Bill (t : Nat) (L R : Mask p) (A C : Request p) (u : Int) : Prop :=
  ∃ l r, Limit t L A l ∧ Limit t R C.reverse r ∧ l+r ≤ u

def Pin (S L : Mask p) (A : Request p) := ∃ x, S x ∧ ¬ L x ∧ Free x A

structure Window (t : Nat) (L R : Mask p) (A B C : Request p) (u : Int) : Prop where
  gap : ∀ P Q, B = P++Q → Bill t L R (A++P) (Q++C) (u+1)
  atMove : ∀ P M Q, B = P++M::Q → Bill t L R (A++P++[M]) (M::(Q++C)) u

def Zone (t : Nat) (S L R : Mask p) (W : Request p) (u : Int) : Prop :=
  ∃ A B C, W=A++B++C ∧ Pin S L A ∧ Pin S R C ∧ Window t L R A B C u

theorem Bill.flip (f : Bill t L R A C u) : Bill t R L C.reverse A.reverse u := by
  obtain ⟨l,r,a,c,e⟩ := f
  exact ⟨r,l,c,by simpa using a,by omega⟩

theorem Pin.rev (f : Pin S L A) : Pin S L A.reverse := by
  obtain ⟨x,s,l,g⟩ := f
  exact ⟨x,s,l,by simpa [Free] using g⟩

theorem Pin.shrink (f : Pin S L A) (sub : X.Sublist A) : Pin S L X := by
  obtain ⟨x,s,l,g⟩ := f
  exact ⟨x,s,l,fun M h => g _ (sub.subset h)⟩

theorem Window.rev (f : Window t L R A B C u) :
    Window t R L C.reverse B.reverse A.reverse u := by
  constructor
  · intro P Q eq
    have r := congrArg List.reverse eq
    simp only [List.reverse_append,List.reverse_reverse] at r
    simpa using (f.gap _ _ r).flip
  · intro P M Q eq
    have r := congrArg List.reverse eq
    simp only [List.reverse_append,List.reverse_reverse,List.reverse_cons,List.append_assoc,
      List.singleton_append] at r
    simpa [List.reverse_append,List.append_assoc] using (f.atMove _ _ _ r).flip

theorem Zone.rev (f : Zone t S L R W u) : Zone t S R L W.reverse u := by
  obtain ⟨A,B,C,rfl,l,r,z⟩ := f
  exact ⟨_,_,_,by simp [List.append_assoc],r.rev,l.rev,z.rev⟩

theorem Window.trim (f : Window t L R A (P++B) C u) :
    Window t L R (A++P) B C u := by
  constructor
  · intro X Y e
    simpa [List.append_assoc] using f.gap (P++X) Y (by simp [e,List.append_assoc])
  · intro X M Y e
    simpa [List.append_assoc] using f.atMove (P++X) M Y (by simp [e,List.append_assoc])

theorem Window.of_bill (f : Bill t L R (A++B++C) (A++B++C) u) :
    Window t L R A B C u := by
  obtain ⟨l,r,left,right,h⟩ := f
  constructor
  · intro P Q e
    subst B
    refine ⟨l,r,weaken left ?_,weaken right (List.Sublist.reverse ?_),by omega⟩
    · rw [← List.append_assoc]
      exact (List.sublist_append_left ..).trans (List.sublist_append_left ..)
    · simp only [List.append_assoc]
      exact (List.sublist_append_right ..).trans (List.sublist_append_right ..)
  · intro P M Q e
    subst B
    refine ⟨l,r,weaken left ?_,weaken right (List.Sublist.reverse ?_),h⟩
    · simp [List.append_assoc]
    · simp only [List.append_assoc,List.cons_append]
      exact (List.sublist_append_right ..).trans (List.sublist_append_right ..)

theorem Zone.start (l : Pin S L []) (r : Pin S R [])
    (f : Bill t L R W W u) : Zone t S L R W u :=
  ⟨[],W,[],by simp,l,r,Window.of_bill (by simpa using f)⟩

theorem Zone.absorbLeft (z : Zone t S L R W u) (le : ∀ x, E x → L x)
    (pr : Within L P) : Zone t S E R (P++W) u := by
  obtain ⟨A,B,C,rfl,⟨x,s,no,free⟩,r,f⟩ := z
  have extra : Free x P := fun M mem mx => no (pr M mem x mx)
  refine ⟨P++A,B,C,by simp [List.append_assoc],⟨x,s,fun h => no (le _ h),extra.append free⟩,r,?_⟩
  constructor
  · intro X Y eq
    obtain ⟨l,d,lo,hi,sum⟩ := f.gap X Y eq
    exact ⟨l,d,by simpa [List.append_assoc] using absorb lo le pr,hi,sum⟩
  · intro X M Y eq
    obtain ⟨l,d,lo,hi,sum⟩ := f.atMove X M Y eq
    exact ⟨l,d,by simpa [List.append_assoc] using absorb lo le pr,hi,sum⟩

theorem Zone.absorbRight (z : Zone t S L R W u) (le : ∀ x, E x → R x)
    (pr : Within R P) : Zone t S L E (W++P) u := by
  have q := z.rev.absorbLeft le (P:=P.reverse) (by simpa [Within] using pr)
  simpa using q.rev

def Credit (t : Nat) (L : Mask p) (x : Fin p) (g : Int) : Prop :=
  g=0 ∨ (¬L x ∧ g=((2^t : Nat) : Int))
def Paid (g : Int) (A X : Request p) : Prop := g=0 ∨ X.length < A.length

theorem Paid.more (f : Paid g A X) (s : Y.length ≤ B.length) : Paid g (A++B) (X++Y) := by
  simp only [Paid,List.length_append] at *
  omega

theorem Paid.back (f : Paid g C Z) (s : Y.length ≤ B.length) : Paid g (B++C) (Y++Z) := by
  simp only [Paid,List.length_append] at *
  omega

theorem Walk.lower (l : Walk x A X i) (pay : Credit t L x g) (use : Paid g A X)
    (f : Limit t L A b) : Limit t L X (b-g+(A.length : Int)-X.length) := by
  by_cases zero : g=0
  · have lim := weaken f l.sub
    intro a w u s n k e
    have := lim a w u s n k e
    have sz := l.size
    omega
  obtain ⟨no,rfl⟩ := pay.resolve_left zero
  exact l.collect (use.resolve_left zero) no f

theorem Bill.delete (f : Bill t L R A C u) (l : Walk x A X i) (r : Walk j C Z y)
    (lc : Credit t L x g) (rc : Credit t R y h) (lp : Paid g A X) (rp : Paid h C Z)
    (eq : u-g-h+(A.length : Int)-X.length+C.length-Z.length=b) :
    Bill t L R X Z b := by
  obtain ⟨a,d,lo,hi,sum⟩ := f
  have rev : Paid h C.reverse Z.reverse := by simpa [Paid] using rp
  refine ⟨_,_,l.lower lc lp lo,r.rev.lower rc rev hi,?_⟩
  simp only [List.length_reverse]
  omega


theorem Walk.gap (m : Walk i B (P++Q) j) :
    ∃ a U V, B = U++V ∧ Walk i U P a ∧ Walk a V Q j := by
  cases Q with
  | nil =>
    rw [List.append_nil] at m
    exact ⟨_,_,[],(List.append_nil _).symm,m,.nil _⟩
  | cons z zs =>
    obtain ⟨a,U,V,rfl,l,f,r⟩ := m.kept
    exact ⟨a,U,_,rfl,l,.see f r⟩

def debit (u g h : Int) (W U : Request p) := u-g-h+(W.length : Int)-U.length

theorem Window.project (f : Window t L R A B C u)
    (l : Walk x A X i) (m : Walk i B Y j) (r : Walk j C Z y)
    (lc : Credit t L x g) (rc : Credit t R y h) (lp : Paid g A X) (rp : Paid h C Z) :
    Window t L R X Y Z (debit u g h (A++B++C) (X++Y++Z)) := by
  constructor
  · intro P Q e
    subst Y
    obtain ⟨a,U,V,rfl,left,right⟩ := m.gap
    apply (f.gap U V rfl).delete (l.append left) (right.append r) lc rc
      (lp.more left.size) (rp.back right.size)
    simp only [debit,List.length_append]; omega
  · intro P M Q e
    subst Y
    obtain ⟨a,U,V,rfl,left,no,right⟩ := m.kept
    have one : Walk a [M] [M] a := .see no (.nil _)
    apply (f.atMove U M V rfl).delete ((l.append left).append one)
      (.see no (right.append r)) lc rc ((lp.more left.size).more one.size) _
    · simp only [debit,List.length_append,List.length_cons,List.length_nil]; omega
    · exact rp.back (B:=M::V) (Y:=M::Q) (by
        simp only [List.length_cons]; have := right.size; omega)

theorem Window.empty (f : Bill t L R A C (u+1)) : Window t L R A [] C u := by
  constructor
  · intro P Q eq
    simp only [eq_comm,List.append_eq_nil_iff] at eq
    obtain ⟨rfl,rfl⟩ := eq
    simpa using f
  · intro P M Q eq; simp at eq

def Earn (t : Nat) (S L : Mask p) (x : Fin p) (g : Int) :=
  Credit t L x g ∧ (g ≠ 0 → S x)

def Ready (t : Nat) (S L R : Mask p) (x y : Fin p) (g h u : Int) (C Z : Request p) : Prop :=
  ∀ {A B X Y : Request p} {i j : Fin p},
    Window t L R A B C u →
    Walk x A X i → Walk i B Y j → Walk j C Z y →
    Pin S L X → Pin S R Z → Paid g A X → Paid h (B++C) (Y++Z) →
    Zone t S L R (X++Y++Z) (debit u g h (A++B++C) (X++Y++Z))

theorem trimLeft (lc : Earn t S L x g) (rc : Earn t S R y h)
    (next : Ready t S L R x y g h u C Z)
    (f : Window t L R A B C u) (l : Walk x A X i) (m : Walk i B Y j) (r : Walk j C Z y)
    (pin : Pin S L X) (endpin : Pin S R Z)
    (lp : Paid g (A++B) (X++Y)) (rp : Paid h (B++C) (Y++Z)) :
    Zone t S L R (X++Y++Z) (debit u g h (A++B++C) (X++Y++Z)) := by
  by_cases done : Paid g A X
  · exact next f l m r pin endpin done rp
  have nz : g ≠ 0 := fun e => done (.inl e)
  have eq : X.length = A.length := by have := l.size; unfold Paid at done; omega
  obtain ⟨ei,ex,free⟩ := l.fixed eq
  subst i X
  have lt : Y.length < B.length := by
    simp only [Paid,List.length_append] at lp; omega
  obtain ⟨P,z,Q,V,rfl,rfl,ok,ne,w⟩ := m.first lt
  let T := ends x z
  have segment : Walk x (P++[T]) P z := by
    simpa using (Walk.idle ok).append (.go ne (.nil _))
  have left := l.append segment
  have paid : Paid g (A++(P++[T])) (A++P) := .inr (by simp)
  have newpin : Pin S L (A++P) :=
    ⟨x,lc.2 nz,(lc.1.resolve_left nz).1,free.append ok⟩
  by_cases more : Paid h (Q++C) (V++Z)
  · have win : Window t L R (A++(P++[T])) Q C u := by
      apply Window.trim
      simpa [T] using f
    simpa only [T,List.append_assoc,List.singleton_append] using
      next win left w r newpin endpin paid more
  have nr : h ≠ 0 := fun e => more (.inl e)
  have tail := w.append r
  have equal : (V++Z).length = (Q++C).length := by
    have := tail.size; unfold Paid at more; omega
  obtain ⟨ey,back,idle⟩ := tail.fixed equal
  subst z
  have newend : Pin S R (V++Z) :=
    ⟨_,rc.2 nr,(rc.1.resolve_left nr).1,by rwa [back]⟩
  have right : Walk x (T::(Q++C)) (V++Z) y := .go ne tail
  have core := f.atMove P T Q rfl
  refine ⟨A++P,[],V++Z,by simp [List.append_assoc],newpin,newend,Window.empty ?_⟩
  rw [List.append_assoc A P [T]] at core
  apply core.delete left right lc.1 rc.1 paid (.inr (by simp [equal]))
  simp only [debit,List.length_append,List.length_cons,List.length_nil] at *
  omega

theorem Window.delete (f : Window t L R A B C u)
    (l : Walk x A X i) (m : Walk i B Y j) (r : Walk j C Z y)
    (lc : Earn t S L x g) (rc : Earn t S R y h)
    (pin : Pin S L A) (endpin : Pin S R C)
    (lp : Paid g (A++B) (X++Y)) (rp : Paid h (B++C) (Y++Z)) :
    Zone t S L R (X++Y++Z) (debit u g h (A++B++C) (X++Y++Z)) := by
  apply trimLeft lc rc _ f l m r (pin.shrink l.sub) (endpin.shrink r.sub) lp rp
  intro A B X Y i j win l m r lpin rpin left right
  have e : debit u g h (A++B++C) (X++Y++Z) =
      debit u h g (C.reverse++B.reverse++A.reverse) (Z.reverse++Y.reverse++X.reverse) := by
    simp only [debit,List.length_append,List.length_reverse]
    omega
  rw [e]
  suffices q : Zone t S R L (Z.reverse++Y.reverse++X.reverse)
      (debit u h g (C.reverse++B.reverse++A.reverse) (Z.reverse++Y.reverse++X.reverse)) by
    simpa only [List.reverse_append,List.reverse_reverse,List.append_assoc] using q.rev
  apply trimLeft rc lc _ win.rev r.rev m.rev l.rev rpin.rev lpin.rev
  · simp only [Paid,List.length_append,List.length_reverse] at right ⊢; omega
  · exact (show Paid g A.reverse X.reverse by simpa [Paid] using left).back m.rev.size
  intro D F I J a b w d q s pd ps paid _
  exact ⟨I,J,_,rfl,pd,ps,w.project d q s rc.1 lc.1 paid (by simpa [Paid] using left)⟩

end Hanoi.Replay.AllPegWitness

end ModHanoiIntervalWindow

section ModHanoiIntervalBag

/-! Local boards. The interfaces L and R need only be proper subsets of
the board. No global assumption on the reappearance of peg names is needed. -/
noncomputable section
open Classical
namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}
variable {g h : Int} {a r : Nat}

def Part (D S : Mask p) := ∀ x, D x → S x
def minus (S : Mask p) (x : Fin p) : Mask p := fun i => S i ∧ i ≠ x
def blank : Mask p := fun _ => False
def whole : Mask p := fun _ => True

def points (S : Mask p) := (List.finRange p).filter (fun i => decide (S i))
def num (S : Mask p) := (points S).length

@[simp] theorem has (x : Fin p) : x ∈ points S ↔ S x := by
  simp [points,rank_mem x]

theorem order (S : Mask p) : (points S).Pairwise (· < ·) :=
  (rank_order _).filter _

theorem distinct (i j : Fin (num S))
    (e : (points S).get i = (points S).get j) : i=j := by
  have h := List.pairwise_iff_getElem.mp (order S)
  change Fin (points S).length at i j
  rw [List.get_eq_getElem,List.get_eq_getElem] at e
  by_cases lt : i.val < j.val
  · exact False.elim ((Fin.ne_of_lt (h _ _ i.isLt j.isLt lt)) e)
  by_cases gt : j.val < i.val
  · exact False.elim ((Fin.ne_of_lt (h _ _ j.isLt i.isLt gt)) e.symm)
  omega

theorem num_sub (sx : S x) : num (minus S x)+1 = num S := by
  have nd : (points S).Nodup := (order S).imp (fun h => Fin.ne_of_lt h)
  have eq : points (minus S x) = (points S).erase x := by
    rw [nd.erase_eq_filter]
    unfold points
    rw [List.filter_filter]
    congr 1
    funext i
    by_cases h : S i <;> by_cases g : i = x <;> simp [minus,h,g]
  have mem : x ∈ points S := (has _).mpr sx
  rw [num,eq,List.length_erase_of_mem mem,num]
  have := List.length_pos_of_mem mem
  omega

theorem part_size (sub : Part D S) : num D ≤ num S := by
  have eq : points D = (points S).filter (fun i => decide (D i)) := by
    unfold points
    rw [List.filter_filter]
    congr 1
    funext i
    by_cases h : D i
    · simp [h,sub i h]
    · simp [h]
  rw [num,eq]
  exact List.filter_sublist.length_le

@[simp] theorem num_whole : num (whole (p:=p)) = p := by
  have e : points (whole (p:=p)) = List.finRange p := List.filter_eq_self.mpr (by
    simp [whole]; exact fun _ => @decide_eq_true True (propDecidable True) trivial)
  rw [num,e,List.length_finRange]
@[simp] theorem num_blank : num (blank (p:=p)) = 0 := by
  simp [num,points,blank]; exact fun _ => @decide_eq_false False (propDecidable False) (fun h => h)

theorem restrict_num (sx : S x) : ∃ f : Fin p → Fin (num S),
    ∀ i j, S i → S j → f i = f j → i=j := by
  have pos := List.length_pos_of_mem ((has _).mpr sx)
  have ex (i : Fin p) (h : S i) : ∃ j : Fin (num S), (points S).get j = i :=
    List.get_of_mem ((has _).mpr h)
  let f (i : Fin p) : Fin (num S) := if h : S i then (ex i h).choose else ⟨0,pos⟩
  have eq (i) (h : S i) : (points S).get (f i) = i := by
    simpa [f,h] using (ex i h).choose_spec
  exact ⟨f,fun i j a b e => (eq i a).symm.trans
    ((congrArg (points S).get e).trans (eq j b))⟩

def Old (t p : Nat) := ∀ a, a ≤ p → Support a (2^t) (cap t a)

theorem limit_here (old : Old t p) (sx : S x) (part : Part L S) (inS : Within S W) :
    Limit t L W (cap t (num S)) := by
  obtain ⟨f,inj⟩ := restrict_num sx
  have sz : num S ≤ p := by simpa using part_size (S:=whole) (D:=S) (fun _ _ => trivial)
  exact initial_limit (old _ sz) f inj part inS

theorem limit_full (f : Limit t S W b) : (cap t (num S) : Int) ≤ b :=
  absorbed f (points S).get distinct (fun i => (has _).mp (List.get_mem _ i))

theorem limit_nil (f : Limit t L W b) : 0 ≤ b := by
  have h := f [] (by simp [Within]) [] (List.nil_sublist _) 0 0
    ⟨fun i => Fin.elim0 i,[],.done _,fun i => Fin.elim0 i,rfl⟩
  simpa using h

theorem Walk.source (f : Walk x A X y) (less : X.length < A.length) (ins : Within S A) :
    S x := by
  obtain ⟨P,z,Q,V,rfl,_,_,_,_⟩ := f.first less
  exact ins (ends x z) (by simp) x (.inl rfl)

theorem mono_cap (t : Nat) {i j : Nat} (h : i ≤ j) : cap t i ≤ cap t j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    apply Nat.le_trans ih
    cases t <;> simp [cap]; omega

theorem rise (t a : Nat) :
    cap (t+1) (a+1) = cap (t+1) a + 2*cap t (a+1) + a := by rw [cap]

def link (t : Nat) (S : Mask p) : Int := cap (t+1) (num S)
def low (t : Nat) (S : Mask p) : Int := cap t (num S)
def costOf (t : Nat) (S : Mask p) (u : Int) := link t S - 2*low t S + u
def rankOf (S : Mask p) := 3^(num S)

structure Bag (t : Nat) (L R S : Mask p) (W : Request p) (u : Int) : Prop where
  left : Part L S
  right : Part R S
  inside : Within S W
  zone : Zone t S L R W u
  tiny : num S = 1 → 0 ≤ u

theorem Bag.turn (b : Bag t L R S W u) : Bag t R L S W.reverse u :=
  ⟨b.right,b.left,by simpa [Within] using b.inside,b.zone.rev,b.tiny⟩

theorem Bag.extendL (b : Bag t L R S W u) (le : Part E L) (prep : Within L P) :
    Bag t E R S (P++W) u := by
  refine ⟨fun x h => b.left x (le x h),b.right,?_,b.zone.absorbLeft le prep,b.tiny⟩
  intro M m x h
  rcases List.mem_append.mp m with z|z
  · exact b.left _ (prep _ z _ h)
  · exact b.inside _ z _ h

theorem Bag.extendR (b : Bag t L R S W u) (le : Part E R) (prep : Within R P) :
    Bag t L E S (W++P) u := by
  simpa using (b.turn.extendL le (P:=P.reverse) (by simpa [Within] using prep)).turn

theorem Bag.empty (b : Bag t L R S [] u) : link t R ≤ costOf t S u := by
  obtain ⟨A,B,C,_,_,⟨x,s,no,_⟩,win⟩ := b.zone
  obtain ⟨_,_,l,r,ineq⟩ := win.gap [] B rfl
  have lb := limit_nil l
  have rb := limit_nil r
  have sz := num_sub s
  have sm := part_size (S:=minus S x) (D:=R)
    (fun y hy => ⟨b.right _ hy,fun eq => no (eq ▸ hy)⟩)
  have m := mono_cap (t+1) sm
  unfold costOf link low
  rw [← sz,rise]
  by_cases pos : num (minus S x) = 0
  · rw [pos,one]
    rw [pos] at m
    have := b.tiny (by omega)
    omega
  · omega

theorem Walk.two_pegs (f : Walk x A X y) (less : X.length < A.length) (ins : Within S A) :
    2 ≤ num S := by
  have s := f.source less ins
  obtain ⟨P,z,Q,V,rfl,_,_,ne,_⟩ := f.first less
  have zS : S z := ins (ends x z) (by simp) z (.inr rfl)
  have zE : minus S x z := ⟨zS,ne.symm⟩
  have pos : 0 < num (minus S x) := List.length_pos_of_mem ((has z).mpr zE)
  have := num_sub s
  omega

/-- The word can be split into two parts, each omitting a private
peg, with one unit of slack between the two replay bounds. -/
def Divide (t : Nat) (L R S : Mask p) (W : Request p) (u : Int) : Prop :=
  ∃ x y A C, W = A++C ∧ S x ∧ ¬L x ∧ S y ∧ ¬R y ∧ x ≠ y ∧
    Free x A ∧ Free y C ∧ Bill t L R A C (u+1)

theorem Divide.turn (d : Divide t L R S W u) : Divide t R L S W.reverse u := by
  obtain ⟨x,y,A,C,rfl,s,l,t,r,n,f,g,b⟩ := d
  exact ⟨y,x,C.reverse,A.reverse,by simp,t,r,s,l,n.symm,by simpa [Free] using g,
    by simpa [Free] using f,b.flip⟩

theorem can_pay {i : Fin p} (solid : ¬Divide t L R S (A++B++C) u)
    (f : Window t L R A B C u) (pin : Pin S R C)
    (l : Walk x (A++B) X i) (r : Walk i C Z y)
    (lc : Earn t S L x g) (req : g ≠ 0 → X.length+Z.length < (A++B).length+C.length ∨ R y) :
    Paid g (A++B) X := by
  by_cases nz : g=0
  · exact .inl nz
  right
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨eq,ex,off⟩ := l.fixed (Nat.le_antisymm l.size bad)
  subst i
  obtain ⟨z,sz,no,free⟩ := pin
  have ne : x ≠ z := by
    rintro rfl
    obtain ⟨rfl,ey⟩ := r.untouched free
    rcases req nz with lt|ry
    · rw [ex,ey] at lt; omega
    · exact no ry
  exact solid ⟨_,_,_,_,rfl,lc.2 nz,(lc.1.resolve_left nz).1,sz,no,ne,off,free,
    by simpa using f.gap B [] (by simp)⟩

def unitCredit (t : Nat) : Int := (2^t : Nat)
def port (t : Nat) (L : Mask p) (x : Fin p) : Int := if L x then unitCredit t else 0

/-- A moving disk has one credit per end, except at a shared peg.
For a stationary disk we account for the difference in interface occupancy. -/
structure Pays (t : Nat) (L R : Mask p) (x y : Fin p) (W U : Request p) (v : Int) : Prop where
  left : port t L x - port t R y ≤ v
  right : port t R y - port t L x ≤ v
  active : U.length < W.length → 2*unitCredit t - port t L x - port t R y ≤ v

theorem credit_exists (ins : Within S W) (l : Part L S) (r : Part R S)
    (w : Walk x W U y) (t : Nat) :
    ∃ g h, Earn t S L x g ∧ Earn t S R y h ∧
      (g ≠ 0 → U.length < W.length ∨ R y) ∧
      (h ≠ 0 → U.length < W.length ∨ L x) ∧ Pays t L R x y W U (g+h) := by
  have pos : 0 ≤ unitCredit t := Int.natCast_nonneg _
  by_cases act : U.length < W.length
  · have a := w.source act ins
    have c : S y := w.rev.source (by simpa using act) (by simpa [Within] using ins)
    refine ⟨unitCredit t-port t L x,unitCredit t-port t R y,?_,?_,fun _ => .inl act,
      fun _ => .inl act,?_⟩
    · by_cases e : L x
      · exact ⟨.inl (by simp [port,e]),fun _ => a⟩
      · exact ⟨.inr ⟨e,by simp [port,e,unitCredit]⟩,fun _ => a⟩
    · by_cases e : R y
      · exact ⟨.inl (by simp [port,e]),fun _ => c⟩
      · exact ⟨.inr ⟨e,by simp [port,e,unitCredit]⟩,fun _ => c⟩
    · constructor <;> unfold port <;> split <;> split <;> omega
  obtain ⟨ey,_,_⟩ := w.fixed (by have := w.size; omega)
  subst y
  have z (D : Mask p) : Earn t S D x 0 := ⟨.inl rfl,fun h => False.elim (h rfl)⟩
  by_cases a : L x <;> by_cases b : R x
  · exact ⟨0,0,z _,z _,by simp,by simp,by constructor <;> simp [port,a,b,act]⟩
  · refine ⟨0,unitCredit t,z _,⟨.inr ⟨b,rfl⟩,fun _ => l _ a⟩,by simp,fun _ => .inr a,?_⟩
    constructor <;> simp only [port,ite_eq_left a,ite_eq_right b] <;> omega
  · refine ⟨unitCredit t,0,⟨.inr ⟨a,rfl⟩,fun _ => r _ b⟩,z _,fun _ => .inr b,by simp,?_⟩
    constructor <;> simp only [port,ite_eq_right a,ite_eq_left b] <;> omega
  · exact ⟨0,0,z _,z _,by simp,by simp,by constructor <;> simp [port,a,b,act]⟩

theorem Bag.project (bag : Bag t L R S W u) (w : Walk x W U y)
    (solid : ¬ Divide t L R S W u) :
    ∃ v, Bag t L R S U v ∧ Pays t L R x y W U
      (costOf t S u - costOf t S v + W.length - U.length) := by
  obtain ⟨g,h,lc,rc,lreq,rreq,pay⟩ := credit_exists bag.inside bag.left bag.right w t
  have small : num S = 1 → 0 ≤ debit u g h W U := by
    intro one
    have lt : ¬U.length < W.length := fun h => by have := w.two_pegs h bag.inside; omega
    obtain ⟨e,_,_⟩ := w.fixed (by have := w.size; omega)
    subst y
    have gn : g=0 := by
      by_cases nz : g=0
      · exact nz
      have r := bag.right _ ((lreq nz).resolve_left lt)
      obtain ⟨_,_,_,_,_,⟨z,zs,no,_⟩,_⟩ := bag.zone
      have ne : x ≠ z := fun eq => no (eq ▸ (lreq nz).resolve_left lt)
      have mem : minus S z x := ⟨r,ne⟩
      have pos : 0 < num (minus S z) := List.length_pos_of_mem ((has x).mpr mem)
      have := num_sub zs; omega
    have hn : h=0 := by
      by_cases nz : h=0
      · exact nz
      have l := bag.left _ ((rreq nz).resolve_left lt)
      obtain ⟨_,_,_,_,⟨z,zs,no,_⟩,_⟩ := bag.zone
      have ne : x ≠ z := fun eq => no (eq ▸ (rreq nz).resolve_left lt)
      have mem : minus S z x := ⟨l,ne⟩
      have pos : 0 < num (minus S z) := List.length_pos_of_mem ((has x).mpr mem)
      have := num_sub zs; omega
    have := bag.tiny one
    have := w.size
    unfold debit; omega
  refine ⟨debit u g h W U,⟨bag.left,bag.right,fun M h => bag.inside M (w.sub.subset h),?_,small⟩,?_⟩
  · obtain ⟨A,B,C,eq,left,right,f⟩ := bag.zone
    subst W
    obtain ⟨j,P,Z,e,ab,r⟩ := w.cut
    subst U
    obtain ⟨i,X,Y,e,l,m⟩ := ab.cut
    subst P
    have lp := can_pay solid f right (l.append m) r lc (fun nz => by
      simpa only [List.length_append] using lreq nz)
    have s : ¬Divide t R L S (C.reverse++B.reverse++A.reverse) u := by
      intro d; exact solid (by simpa [List.append_assoc] using d.turn)
    have rp := can_pay s f.rev left.rev (r.rev.append m.rev) l.rev rc (fun nz => by
      simp only [List.length_append,List.length_reverse] at *
      rcases rreq nz with q|q
      · exact .inl (by omega)
      · exact .inr q)
    apply f.delete l m r lc rc left right lp
    simp only [Paid,List.length_append,List.length_reverse] at rp ⊢; omega
  · rw [show costOf t S u - costOf t S (debit u g h W U) + W.length - U.length =
        g+h by unfold costOf debit; omega]
    exact pay

end Hanoi.Replay.AllPegWitness
end

end ModHanoiIntervalBag

section ModHanoiIntervalChain

/-! A chain is assembled at shared interfaces. A failing local deletion
reduces the rank in any enclosing closed chain. End caps model empty contexts. -/
noncomputable section
open Classical
namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}
variable {g h : Int} {a r : Nat}
variable {r₁ r₂ k k' : Nat} {c d e : Int}

@[simp] theorem link_blank : link t (blank (p:=p)) = 0 := by simp [link,cap]

inductive Chain (t : Nat) : Mask p → Mask p → Request p → Nat → Int → Prop
  | single {L R S : Mask p} {W : Request p} {u : Int} (b : Bag t L R S W u) :
      Chain t L R W (rankOf S) (costOf t S u)
  | glue {L D R : Mask p} {A B : Request p} {i j : Nat} {c d : Int}
      (l : Chain t L D A i c) (r : Chain t D R B j d) :
      Chain t L R (A++B) (i+j) (c+d-link t D)

theorem Chain.turn (q : Chain t L R W k c) : Chain t R L W.reverse k c := by
  induction q with
  | single b => exact .single b.turn
  | @glue _ _ _ _ _ i j u v _ _ l r =>
    rw [List.reverse_append,Nat.add_comm i j,Int.add_comm u v]
    exact .glue r l

theorem Chain.extendR (q : Chain t L R W k c) (sub : Part E R) (prep : Within R P) :
    Chain t L E (W++P) k c := by
  induction q with
  | single b => exact .single (b.extendR sub prep)
  | glue l _ _ ih =>
    rw [List.append_assoc]
    exact .glue l (ih sub prep)

theorem Chain.empty (q : Chain t L R [] k c) : link t R ≤ c := by
  generalize eq : ([] : Request p) = W at q
  induction q with
  | @single _ _ _ V _ b =>
    subst V
    exact b.empty
  | glue _ _ l r =>
    rw [eq_comm,List.append_eq_nil_iff] at eq
    have := l eq.1.symm
    have := r eq.2.symm
    omega

/-- A surrounding chain can be absent only at the free boundary. -/
def Side (t : Nat) (L R : Mask p) (W : Request p) (k : Nat) (c : Int) : Prop :=
  Chain t L R W k c ∨ (L=blank ∧ R=blank ∧ W=[] ∧ k=0 ∧ c=0)

theorem Side.turn (q : Side t L R W k c) : Side t R L W.reverse k c := by
  rcases q with w|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .inl w.turn
  · exact .inr ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Side.join (q : Side t L D A r₁ c) (r : Chain t D R B r₂ d) :
    Chain t L R (A++B) (r₁+r₂) (c+d-link t D) := by
  rcases q with w|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .glue w r
  · simpa using r

theorem Side.before (q : Side t D R B r₂ d) (l : Chain t L D A r₁ c) :
    Chain t L R (A++B) (r₁+r₂) (c+d-link t D) := by
  rcases q with w|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .glue l w
  · simpa using l

def Reduce (t : Nat) (L R : Mask p) (W : Request p) (k : Nat) (c : Int) : Prop :=
  ∀ {P Q i j l r}, Side t blank L P i l → Side t R blank Q j r →
    ∃ k' b, Chain t blank blank (P++W++Q) k' b ∧
      k' < i+k+j ∧ b ≤ l+c+r-link t L-link t R

theorem Reduce.left (red : Reduce t L D A r₁ c) (b : Chain t D R B r₂ d) :
    Reduce t L R (A++B) (r₁+r₂) (c+d-link t D) := by
  intro P Q i j l r pre post
  obtain ⟨k,u,net,lt,le⟩ := red pre (.inl (post.before b))
  exact ⟨k,u,by simpa [List.append_assoc] using net,by omega,by omega⟩

theorem Reduce.right (red : Reduce t D R B r₂ d) (a : Chain t L D A r₁ c) :
    Reduce t L R (A++B) (r₁+r₂) (c+d-link t D) := by
  intro P Q i j l r pre post
  obtain ⟨k,u,net,lt,le⟩ := red (.inl (pre.join a)) post
  exact ⟨k,u,by simpa [List.append_assoc] using net,by omega,by omega⟩

theorem full_or_pin (sub : Part L S) : L=S ∨ Pin S L [] := by
  by_cases h : ∀ i, S i → L i
  · exact .inl (by funext i; exact propext ⟨sub i,h i⟩)
  simp only [Classical.not_forall] at h
  obtain ⟨i,s,no⟩ := h
  exact .inr ⟨i,s,no,by simp [Free]⟩

/-- Attach an outer half to its left context. With no private peg it is
absorbed into the context instead, with the same inner interface. -/
theorem attach (old : Old t p) (pre : Side t blank L P k c)
    (outside : Part L E) (inner : Part D E) (privatePeg : Pin E D [])
    (inside : Within E A) (bound : Limit t L A b) :
    ∃ i l, Chain t blank D (P++A) i l ∧ i ≤ k+rankOf E ∧
      l ≤ c + (link t E-low t E+b) - link t L := by
  obtain ⟨x,s,no,f⟩ := privatePeg
  have privatePeg : Pin E D [] := ⟨x,s,no,f⟩
  rcases full_or_pin outside with eq|priv
  · subst L
    have lower : low t E ≤ b := limit_full bound
    rcases pre with net|⟨_,e,_⟩
    · exact ⟨_,_,net.extendR inner inside,by omega,by omega⟩
    · subst E; exact False.elim s
  · have right := limit_here old s inner (W:=A.reverse) (by simpa [Within] using inside)
    have bag : Bag t L D E A (b+low t E) := by
      refine ⟨outside,inner,inside,Zone.start priv privatePeg ⟨b,low t E,bound,right,by omega⟩,?_⟩
      intro _
      have := limit_nil bound
      have h : 0 ≤ low t E := Int.natCast_nonneg _
      omega
    exact ⟨_,_,pre.join (.single bag),by omega,by unfold costOf; omega⟩

theorem attachRight (old : Old t p) (post : Side t R blank Q k c)
    (outside : Part R E) (inner : Part D E) (privatePeg : Pin E D [])
    (inside : Within E A) (bound : Limit t R A.reverse b) :
    ∃ i l, Chain t D blank (A++Q) i l ∧ i ≤ k+rankOf E ∧
      l ≤ c + (link t E-low t E+b) - link t R := by
  obtain ⟨i,l,net,h,e⟩ := attach old post.turn outside inner privatePeg
    (A:=A.reverse) (by simpa [Within] using inside) bound
  exact ⟨i,l,by simpa using net.turn,h,e⟩

theorem balance (e : num E+1=num S) (f : num D+1=num S)
    (i : num L+1=num E) (t : Nat) (sum : g+h ≤ u+1) :
    rankOf E + rankOf D < rankOf S ∧
    (link t E-low t E+g) + (link t D-low t D+h) - link t L ≤ costOf t S u := by
  have d : num D=num L+1 := by omega
  have s : num S=num L+2 := by omega
  constructor
  · unfold rankOf
    rw [← i,d,s,Nat.pow_succ 3 (num L+1)]
    have := Nat.pow_pos (show 0 < 3 by decide) (n:=num L+1)
    omega
  · unfold costOf link low
    rw [← i,d,s]
    have := second t (num L)
    omega

theorem Divide.reduce (div : Divide t L R S W u) (bag : Bag t L R S W u)
    (old : Old t p) : Reduce t L R W (rankOf S) (costOf t S u) := by
  obtain ⟨x,y,A,B,rfl,sx,nl,sy,nr,ne,fa,fb,l,r,bl,br,sum⟩ := div
  let E := minus S x
  let F := minus S y
  let I := minus E y
  have e : Part L E := fun z h => ⟨bag.left z h,fun eq => nl (eq ▸ h)⟩
  have f : Part R F := fun z h => ⟨bag.right z h,fun eq => nr (eq ▸ h)⟩
  have ie : Part I E := fun _ h => h.1
  have jf : Part I F := fun _ h => ⟨h.1.1,h.2⟩
  have ey : E y := ⟨sy,ne.symm⟩
  have fx : F x := ⟨sx,ne⟩
  have privE : Pin E I [] := ⟨y,ey,fun h => h.2 rfl,by simp [Free]⟩
  have privF : Pin F I [] := ⟨x,fx,fun h => h.1.2 rfl,by simp [Free]⟩
  have iA : Within E A := by
    intro M m z h
    exact ⟨bag.inside M (List.mem_append_left _ m) _ h,fun eq => fa M m (eq ▸ h)⟩
  have iB : Within F B := by
    intro M m z h
    exact ⟨bag.inside M (List.mem_append_right _ m) _ h,fun eq => fb M m (eq ▸ h)⟩
  intro P Q k j b d pre post
  obtain ⟨r₁,c₁,left,h₁,b₁⟩ := attach old pre e ie privE iA bl
  obtain ⟨r₂,c₂,right,h₂,b₂⟩ := attachRight old post f jf privF iB br
  obtain ⟨rank,pay⟩ := balance (E:=E) (D:=F) (L:=I) (num_sub sx) (num_sub sy)
    (num_sub ey) t sum
  refine ⟨r₁+r₂,c₁+c₂-link t I,?_,?_,?_⟩
  · simpa only [List.append_assoc] using left.glue right
  · omega
  · omega

theorem Pays.join (a : Pays t L D x z A X g) (b : Pays t D R z y B Y h)
    (l : X.length ≤ A.length) (_r : Y.length ≤ B.length) :
    Pays t L R x y (A++B) (X++Y) (g+h) := by
  obtain ⟨p,q,e⟩ := a
  obtain ⟨s,d,f⟩ := b
  refine ⟨by omega,by omega,?_⟩
  simp only [List.length_append]
  intro lt
  by_cases yes : X.length < A.length
  · have := e yes; omega
  · have := f (by omega); omega

theorem Chain.step (net : Chain t L R W k c) (old : Old t p) (walk : Walk x W U y) :
    Reduce t L R W k c ∨
      ∃ b, Chain t L R U k b ∧ Pays t L R x y W U (c-b+W.length-U.length) := by
  induction net generalizing x y U with
  | @single L R S W u bag =>
    by_cases div : Divide t L R S W u
    · exact .inl (div.reduce bag old)
    · obtain ⟨v,newBag,pay⟩ := bag.project walk div
      exact .inr ⟨_,.single newBag,pay⟩
  | @glue L D R A B i j a b left right ihL ihR =>
    obtain ⟨z,X,Y,rfl,l,r⟩ := walk.cut
    rcases ihL l with red|⟨c,nl,pl⟩
    · exact .inl (red.left right)
    rcases ihR r with red|⟨d,nr,pr⟩
    · exact .inl (red.right left)
    refine .inr ⟨_,nl.glue nr,?_⟩
    have e : a+b-link t D-(c+d-link t D) + (A++B).length - (X++Y).length =
        (a-c+A.length-X.length)+(b-d+B.length-Y.length) := by
      simp only [List.length_append]; omega
    rw [e]
    exact pl.join pr l.size r.size

end Hanoi.Replay.AllPegWitness
end

end ModHanoiIntervalChain

section ModHanoiIntervalUpgrade

/-! Close the induction on a legal word by eliminating its smallest disk
or reducing the sum of powers of three of the local board sizes. -/
noncomputable section
open Classical
namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}
variable {g h : Int} {a r : Nat}
variable {r₁ r₂ k k' : Nat} {c d e : Int}

theorem peel {n length : Nat} (emit : Emits (1+n) [] W length) :
    ∃ x y U, Walk x W U y ∧ U.length < W.length ∧ Emits n [] U U.length := by
  obtain ⟨c,zs,rd,all,_⟩ := emit
  rw [← stack_lower_upper (r:=1) (m:=n) c] at rd
  obtain ⟨xs,ys,U,l,r,⟨_,hit,hit'⟩,_⟩ := Gates.splitAt rd
  have seen : Visits xs 0 := (hit 0).mp (all _)
  obtain ⟨_,mem,_⟩ := seen
  have pos := List.length_pos_of_mem mem
  refine ⟨_,_,_,Walk.of_reads l,?_,_,ys,r,fun i => (hit' i).mp (all _),?_⟩
  · have := l.length; omega
  · simpa using r.length.symm

theorem zero_emits {length : Nat} (emit : Emits 0 [] W length) : W=[] := by
  obtain ⟨c,zs,rd,_,_⟩ := emit
  cases zs with
  | nil => cases rd; rfl
  | cons z zs => exact Fin.elim0 z.1

theorem Reduce.closed (cut : Reduce t blank blank W k c) :
    ∃ k' b, Chain t blank blank W k' b ∧ k' < k ∧ b ≤ c := by
  have emp : Side t (blank (p:=p)) blank [] 0 0 := .inr ⟨rfl,rfl,rfl,rfl,rfl⟩
  simpa using cut emp emp

theorem chain_bound (old : Old t p) (n : Nat) (k : Nat)
    (net : Chain t blank blank W k c) (emit : Emits n [] W W.length) :
    2*unitCredit t*n ≤ (W.length : Int)+c := by
  induction n generalizing W k c with
  | zero =>
    have e := zero_emits emit
    subst W
    have h := net.empty
    simpa using h
  | succ n lower =>
    induction k using Nat.strongRecOn generalizing W c with
    | ind k ih =>
      rw [Nat.add_comm n 1] at emit
      obtain ⟨x,y,U,walk,lt,tail⟩ := peel emit
      rcases net.step old walk with cut|⟨b,next,pay⟩
      · obtain ⟨k',b,next,less,le⟩ := cut.closed
        rw [Nat.add_comm 1 n] at emit
        have bound := ih k' less next emit
        omega
      · have paid := pay.active lt
        have empty (z : Fin p) : port t blank z = 0 := by
          unfold port
          exact ite_eq_right (fun h => h)
        simp only [empty] at paid
        have h := lower k next tail
        rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
        omega

theorem first_chain (old : Old t p) (x : Fin p) (W : Request p) :
    Chain t blank blank W (rankOf (whole (p:=p))) (cap (t+1) p) := by
  let S : Mask p := whole
  have f : Pin S blank [] := ⟨x,trivial,fun h => h,by simp [Free]⟩
  have introL (A : Request p) : Limit t blank A (low t S) :=
    limit_here old (x:=x) (S:=S) trivial (fun _ _ => trivial) (fun _ _ _ _ => trivial)
  have bag : Bag t blank blank S W (low t S + low t S) := by
    refine ⟨fun _ _ => trivial,fun _ _ => trivial,fun _ _ _ _ => trivial,
      Zone.start f f ⟨_,_,introL _,introL _,by omega⟩,?_⟩
    intro _
    have : 0 ≤ low t S := Int.natCast_nonneg _
    omega
  have eq : costOf t S (low t S+low t S) = cap (t+1) p := by
    unfold costOf link
    rw [show num S = p from num_whole]
    omega
  rw [← eq]
  exact .single bag

/-- The general dyadic step. The only supporting lines used to split
or absorb intervals are those at the preceding exponent. -/
theorem upgrade : Upgrade := by
  intro t ih p n c xs leg all
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨W,rd⟩ := (no_requests c xs).mpr leg
    have len : W.length = xs.length := by simpa using rd.length
    have old : Old t p := fun a _ => ih a
    have paid := chain_bound old (n+1) _ (first_chain old (c 0) W)
      ⟨c,xs,rd,all,len.symm⟩
    rw [len] at paid
    rw [Nat.pow_succ,Nat.mul_comm _ 2]
    have eq : 2*unitCredit t*((n+1 : Nat) : Int) =
        ((2*2^t*(n+1) : Nat) : Int) := by simp [unitCredit]
    rw [eq] at paid
    omega


end Hanoi.Replay.AllPegWitness
end

end ModHanoiIntervalUpgrade

section ModHanoiAllExact

/-! Frame–Stewart and essential-path minima for all peg counts.
The recurrence is specified without any reference to legal paths.
The two exactness theorems use the physical peg count p. -/
namespace Hanoi
open Propagation Replay.AllPegWitness

theorem all_plans_exist (i n : Nat) : ∃ f, Plan i n f := by
  induction i with
  | zero => exact ⟨_,.three n⟩
  | succ i ih =>
    obtain ⟨g,large⟩ := ih
    by_cases h : n = 0
    · exact ⟨0,h.symm ▸ Plan.empty i⟩
    · exact ⟨_,by simpa using Plan.split (Nat.pos_of_ne_zero h) (.empty i) large⟩

/-- Minimum cost of a recursive split plan. Only p ≥ 3 is used. -/
noncomputable def frameStewart (p n : Nat) :=
  (least_witness (all_plans_exist (p-3) n)).choose

theorem frameStewart_spec (i n : Nat) :
    Plan i n (frameStewart (i+3) n) ∧ ∀ f, Plan i n f → frameStewart (i+3) n ≤ f := by
  exact (least_witness (all_plans_exist i n)).choose_spec

/-- Three pegs, the empty tower, and the minimum over u+k=n with k positive.
The last two clauses give both the bound for every split and attainment. -/
def FrameStewartRecurrence (F : Nat → Nat → Nat) : Prop :=
  (∀ n, F 3 n = 2^n-1) ∧
  (∀ i, F (i+4) 0 = 0) ∧
  (∀ i u k, 0 < k → F (i+4) (u+k) ≤ 2*F (i+4) u + F (i+3) k) ∧
  (∀ i n, 0 < n → ∃ u k, 0 < k ∧ n = u+k ∧ F (i+4) n = 2*F (i+4) u + F (i+3) k)

theorem frameStewart_recurrence : FrameStewartRecurrence frameStewart := by
  have split (i u k : Nat) (hk : 0 < k) :
      frameStewart (i+4) (u+k) ≤ 2*frameStewart (i+4) u + frameStewart (i+3) k :=
    (frameStewart_spec (i+1) _).2 _ (.split hk (frameStewart_spec (i+1) u).1
      (frameStewart_spec i k).1)
  refine ⟨?_,fun i => Nat.eq_zero_of_le_zero ((frameStewart_spec (i+1) 0).2 0 (.empty i)),
    split,?_⟩
  · have base : ∀ n f, Plan 0 n f → f = 2^n-1 := by
      intro n f h
      cases h
      rfl
    exact fun n => base n _ (frameStewart_spec 0 n).1
  intro i
  suffices step : ∀ n f, Plan (i+1) n f → 0 < n → f = frameStewart (i+4) n →
      ∃ u k, 0 < k ∧ n = u+k ∧
        frameStewart (i+4) n = 2*frameStewart (i+4) u + frameStewart (i+3) k from
    fun n hn => step n _ (frameStewart_spec (i+1) n).1 hn rfl
  intro n f plan hn eq
  cases plan with
  | empty => omega
  | @split _ u k a b hk small large =>
    have first : frameStewart (i+4) u ≤ a := (frameStewart_spec (i+1) u).2 _ small
    have second := (frameStewart_spec i k).2 _ large
    exact ⟨u,k,hk,rfl,Nat.le_antisymm (split i u k hk) (by omega)⟩

theorem FrameStewartRecurrence.unique {F G : Nat → Nat → Nat} (f : FrameStewartRecurrence F)
    (g : FrameStewartRecurrence G) (p n : Nat) (hp : 3 ≤ p) : F p n = G p n := by
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3,by omega⟩
  induction i generalizing n with
  | zero => exact (f.1 n).trans (g.1 n).symm
  | succ i lower =>
    change F (i+4) n = G (i+4) n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases zero : n = 0
      · rw [zero,f.2.1,g.2.1]
      obtain ⟨u,k,hk,ek,ef⟩ := f.2.2.2 i n (by omega)
      obtain ⟨v,j,hj,ej,eg⟩ := g.2.2.2 i n (by omega)
      have hf := f.2.2.1 i v j hj
      have hg := g.2.2.1 i u k hk
      rw [← ej,ih v (by omega),lower j (by omega)] at hf
      rw [← ek,← ih u (by omega),← lower k (by omega)] at hg
      omega

theorem frameStewart_distance (i n : Nat) : distance i n = frameStewart (i+3) n :=
  Nat.le_antisymm ((tower upgrade i n).2.1 _ (frameStewart_spec i n).1)
    ((frameStewart_spec i n).2 _ (tower upgrade i n).1)

/-- Tower transfers between arbitrary distinct pegs. -/
theorem frame_stewart_exact (p n : Nat) (hp : 3 ≤ p) (a b : Fin p) (ab : a ≠ b) :
    (∃ ms : List (Move n p), LegalPath (fun _ => a) ms ∧
      run (fun _ => a) ms = (fun _ => b) ∧ ms.length = frameStewart p n) ∧
    (∀ ms : List (Move n p), LegalPath (fun _ => a) ms →
      run (fun _ => a) ms = (fun _ => b) → frameStewart p n ≤ ms.length) := by
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3,by omega⟩
  have lower := tower_lower i n a b ab
  rw [frameStewart_distance] at lower
  obtain ⟨ms,leg,last,len⟩ := (frameStewart_spec i n).1.transfer a b
  exact ⟨⟨ms,leg,last,Nat.le_antisymm len (lower ms leg last)⟩,lower⟩

/-- Free initial and final configurations. Every disk must move at least once. -/
theorem grosu_exact (p n : Nat) (hp : 3 ≤ p) :
    ∃ f, (if n < p-1 then f = n else 4*f = frameStewart p n + 2*p-1) ∧
      (∃ (c : Board n p) (ms : List (Move n p)), LegalPath c ms ∧
        (∀ j, Essential.Visits ms j) ∧ ms.length = f) ∧
      (∀ (c : Board n p) (ms : List (Move n p)), LegalPath c ms →
        (∀ j, Essential.Visits ms j) → f ≤ ms.length) := by
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3,by omega⟩
  obtain ⟨f,price,path,lower⟩ := gamma upgrade i n
  rw [frameStewart_distance] at price
  exact ⟨f,by split at price <;> split <;> omega,path,lower⟩

end Hanoi

end ModHanoiAllExact
