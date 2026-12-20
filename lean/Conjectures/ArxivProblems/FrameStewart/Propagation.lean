import Conjectures.ArxivProblems.FrameStewart.SmallPegs
import Conjectures.ArxivProblems.FrameStewart.Grosu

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

section ModHanoiPropagation

/-! Propagation of savings in legal tower transfers across peg counts
and Frame–Stewart levels. The first coordinate counts pegs beyond three. -/
namespace Hanoi.Propagation

def width : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | i+1, l+1 => width (i+1) l + width i (l+1)

def start : Nat → Nat → Nat
  | 0, l => l
  | _+1, 0 => 0
  | i+1, l+1 => start (i+1) l + start i (l+1)

def base : Nat → Nat → Nat
  | 0, l => 2^l-1
  | _+1, 0 => 0
  | i+1, l+1 => 2*base (i+1) l + base i (l+1)

def cost (i l e : Nat) := base i l + 2^l*e

private theorem cost_split (i l s t : Nat) :
    cost (i+1) (l+1) (s+t) = 2*cost (i+1) l s + cost i (l+1) t := by
  simp only [cost,base,Nat.mul_add,Nat.pow_succ]
  ac_rfl

def Towers (i n f : Nat) := ∀ a b : Fin (i+3), Reach (n := n) (fun _ => a) (fun _ => b) f

private theorem empty_tower (i : Nat) : Towers i 0 0 := by
  intro a b
  have eq : (fun _ : Fin 0 => a) = (fun _ => b) := funext (fun x => Fin.elim0 x)
  rw [eq]
  exact Reach.refl _

private theorem towers_split {i u k f g : Nat}
    (small : Towers (i+1) u f) (large : Towers i k g) : Towers (i+1) (u+k) (2*f+g) :=
  split_transfer (p := i+3) (by omega) small large

theorem feasible (i n : Nat) : Towers i n (2^n-1) := by
  induction i with
  | zero => exact three_transfer n
  | succ i ih => simpa using towers_split (empty_tower (i+1)) ih

/-- The least budget allowing a transfer for each pair of pegs. All
distinct pairs are equivalent under relabeling, and equal pairs cost zero. -/
noncomputable def distance (i n : Nat) :=
  (least_witness (A := Towers i n) ⟨_,feasible i n⟩).choose

theorem distance_spec (i n : Nat) :
    Towers i n (distance i n) ∧ ∀ f, Towers i n f → distance i n ≤ f :=
  (least_witness (A := Towers i n) ⟨_,feasible i n⟩).choose_spec

theorem tower_lower (i n : Nat) : TowerLowerBound n (i+3) (distance i n) := by
  intro a b ne ms legal last
  exact (distance_spec i n).2 ms.length
    (transfer_on_any_pair ne ⟨ms,legal,last,Nat.le_refl _⟩)

/-- Split plans with a nonempty large tower, using i+3 pegs. -/
inductive Plan : Nat → Nat → Nat → Prop where
  | three (n : Nat) : Plan 0 n (2^n-1)
  | empty (i : Nat) : Plan (i+1) 0 0
  | split {i u k f g : Nat} (positive : 0 < k)
      (small : Plan (i+1) u f) (large : Plan i k g) : Plan (i+1) (u+k) (2*f+g)

theorem Plan.transfer {i n f : Nat} (plan : Plan i n f) : Towers i n f := by
  induction plan with
  | three n => exact three_transfer n
  | empty i => exact empty_tower _
  | split _ _ _ small large => exact towers_split small large

private theorem zero_plan (i : Nat) : Plan i 0 0 := by
  cases i with
  | zero => exact .three 0
  | succ i => exact .empty i

private theorem one_plan (i : Nat) : Plan i 1 1 := by
  induction i with
  | zero => exact .three 1
  | succ i ih => simpa using Plan.split (by decide : 0 < 1) (zero_plan (i+1)) ih

private theorem start_positive (i l : Nat) : 0 < start i (l+1) := by
  induction i with
  | zero => rw [start]; omega
  | succ i ih => rw [start]; omega

theorem cell_plan (i l e : Nat) (room : e ≤ width i l) :
    Plan i (start i l+e) (cost i l e) := by
  induction i generalizing l e with
  | zero =>
    rw [width] at room
    rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
    · simpa [cost,base,start] using Plan.three l
    · have := Nat.two_pow_pos l
      have eq : cost 0 l 1 = 2^(l+1)-1 := by simp [cost,base,Nat.pow_succ]; omega
      rw [eq,start]; exact .three (l+1)
  | succ i lower =>
    induction l generalizing e with
    | zero =>
      rw [width] at room
      rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
      · simpa [start,cost,base] using zero_plan (i+1)
      · simpa [start,cost,base] using one_plan (i+1)
    | succ l previous =>
      let s := min e (width (i+1) l)
      let t := e-s
      have hs : s ≤ width (i+1) l := Nat.min_le_right ..
      have ht : t ≤ width i (l+1) := by rw [width] at room; dsimp [s,t]; omega
      have sum : e=s+t := by dsimp [s,t]; omega
      have h := Plan.split (by have := start_positive i l; omega : 0 < start i (l+1)+t)
        (previous s hs) (lower (l+1) t ht)
      rw [sum,cost_split]
      simpa only [start,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

private theorem plan_size {i n f : Nat} (plan : Plan i n f) : n ≤ f := by
  induction plan with
  | three n => simpa using FrameLevels.three_support 0 n
  | empty _ => exact Nat.le_refl _
  | split _ _ _ _ _ => omega

theorem plan_support (i l : Nat) {n f : Nat} (plan : Plan i n f) :
    base i l+2^l*n ≤ f+2^l*start i l := by
  induction i generalizing l n f with
  | zero =>
    cases plan with
    | three n => simpa only [start,base] using FrameLevels.three_support l n
  | succ i lower =>
    induction l generalizing n f with
    | zero => simpa [start,base] using plan_size plan
    | succ l previous =>
      cases plan with
      | empty =>
        simpa only [base,start,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using
          FrameLevels.combine_support (previous (zero_plan (i+1))) (lower (l+1) (zero_plan i))
      | split _ small large =>
        simpa only [base,start] using FrameLevels.combine_support (previous small) (lower (l+1) large)

/-- The Pascal cell cost minimizes the general Frame–Stewart recurrence. -/
theorem optimal_split_cost (i l e : Nat) (room : e ≤ width i l) :
    Plan i (start i l+e) (cost i l e) ∧ ∀ f, Plan i (start i l+e) f → cost i l e ≤ f := by
  refine ⟨cell_plan i l e room, fun f plan => ?_⟩
  have h := plan_support i l plan
  rw [Nat.mul_add] at h
  unfold cost
  omega

/-- Exact number of moves saved over the affine Frame-Stewart cost. -/
noncomputable def gap (i l e : Nat) := cost i l e - distance i (start i l+e)

theorem gap_split {i l s t : Nat} (hs : s ≤ width (i+1) l) (ht : t ≤ width i (l+1)) :
    2*gap (i+1) l s + gap i (l+1) t ≤ gap (i+1) (l+1) (s+t) := by
  have left := (distance_spec _ _).2 _ (cell_plan _ _ _ hs).transfer
  have right := (distance_spec _ _).2 _ (cell_plan _ _ _ ht).transfer
  have bound := (distance_spec _ _).2 _
    (towers_split (i := i) (u := start (i+1) l+s) (k := start i (l+1)+t)
      (distance_spec ..).1 (distance_spec ..).1)
  have size : start (i+1) (l+1)+(s+t) =
      (start (i+1) l+s)+(start i (l+1)+t) := by rw [start]; omega
  simp only [gap,cost_split,size]
  omega

/-- In a cell of width W, prescribe the offset s in any k of the B
available copies of a cell of width w. x is the number of occupied
slots among those left free. Each prescribed copy saves at least d. -/
private structure Copies (W : Nat) (G : Nat → Nat) (w s d B : Nat) : Prop where
  fit : B*w ≤ W
  gain : ∀ k x, k ≤ B → k*w+x ≤ W → k*d ≤ G (k*s+x)

private theorem no_copies (W : Nat) (G : Nat → Nat) (w s d : Nat) :
    Copies W G w s d 0 := by
  refine ⟨by simp, ?_⟩
  intro k x count _
  have := Nat.eq_zero_of_le_zero count
  simp [this]

private theorem one_copy (G : Nat → Nat) (w s : Nat) : Copies w G w s (G s) 1 := by
  refine ⟨by simp, ?_⟩
  intro k x count room
  rcases (show k=0 ∨ k=1 by omega) with rfl | rfl
  · simp
  · simp only [Nat.one_mul] at room ⊢
    have : x=0 := by omega
    simp [this]

private theorem double_copies {W w s d B : Nat} {G : Nat → Nat} (c : Copies W G w s d B) :
    Copies W (fun e => 2*G e) w s (2*d) B := by
  refine ⟨c.fit, fun k x count room => ?_⟩
  rw [Nat.mul_left_comm k 2 d]
  exact Nat.mul_le_mul_left 2 (c.gain k x count room)

private theorem add_copies {W V w s d A B : Nat} {F G H : Nat → Nat}
    (seed : s ≤ w) (left : Copies W F w s d A) (right : Copies V G w s d B)
    (split : ∀ x y, x ≤ W → y ≤ V → F x + G y ≤ H (x+y)) :
    Copies (W+V) H w s d (A+B) := by
  refine ⟨by rw [Nat.add_mul]; exact Nat.add_le_add left.fit right.fit, ?_⟩
  intro k x count room
  let j := min k A
  let h := k-j
  have ja : j ≤ A := Nat.min_le_right ..
  have hb : h ≤ B := by dsimp [j,h]; omega
  have kh : k=j+h := by dsimp [j,h]; omega
  have jw := Nat.le_trans (Nat.mul_le_mul_right w ja) left.fit
  have hw := Nat.le_trans (Nat.mul_le_mul_right w hb) right.fit
  let u := min x (W-j*w)
  let v := x-u
  have xu : x=u+v := by dsimp [u,v]; omega
  have ur : j*w+u ≤ W := by dsimp [u]; omega
  have vr : h*w+v ≤ V := by rw [kh,Nat.add_mul] at room; dsimp [v,u]; omega
  have bound := Nat.le_trans (Nat.add_le_add (left.gain j u ja ur) (right.gain h v hb vr))
    (split (j*s+u) (h*s+v)
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left j seed) _) ur)
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left h seed) _) vr))
  rw [kh,xu,Nat.add_mul,Nat.add_mul]
  simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using bound

private theorem cell_copies (i l s : Nat) (seed : s ≤ width (i+1) (l+1)) (a b : Nat) :
    Copies (width (i+1+a) (l+1+b)) (gap (i+1+a) (l+1+b))
      (width (i+1) (l+1)) s (2^b * gap (i+1) (l+1) s) (width a b) := by
  have wz (a : Nat) : width a 0=1 := by cases a <;> rw [width]
  have zw (b : Nat) : width 0 b=1 := by rw [width]
  have step (a b : Nat) : width (a+1) (b+1)=width (a+1) b+width a (b+1) := by rw [width]
  have doubleCost (b d : Nat) : 2^(b+1)*d = 2*(2^b*d) := by rw [Nat.pow_succ]; ac_rfl
  induction a generalizing b with
  | zero =>
    induction b with
    | zero => simpa [width] using one_copy (gap (i+1) (l+1)) (width (i+1) (l+1)) s
    | succ b ih =>
      have h := add_copies seed (double_copies ih)
        (no_copies (width i (l+1+b+1)) (gap i (l+1+b+1)) _ _ _)
        (fun _ _ hs ht => gap_split hs ht)
      rw [Nat.add_zero, Nat.add_succ (l+1), step i (l+1+b), doubleCost, zw]
      simpa only [Nat.add_zero,zw] using h
  | succ a lower =>
    induction b with
    | zero =>
      have h := add_copies seed
        (no_copies (width (i+1+a+1) l) (fun x => 2*gap (i+1+a+1) l x) _ _ _)
        (lower 0) (fun _ _ hs ht => gap_split hs ht)
      rw [Nat.add_succ (i+1), Nat.add_zero (l+1), step (i+1+a) l, wz]
      simpa only [Nat.add_zero,Nat.zero_add,wz] using h
    | succ b previous =>
      have right := lower (b+1)
      rw [doubleCost] at right
      rw [Nat.add_succ (i+1),Nat.add_succ (l+1),step (i+1+a) (l+1+b),step a b,doubleCost]
      exact add_copies seed (double_copies previous) right (fun _ _ hs ht => gap_split hs ht)

/-- Finite propagation inequality. k seed copies use the same offset s.
The remaining x slots can be filled independently anywhere in the tree. -/
theorem propagate (i l s a b k x : Nat) (seed : s ≤ width (i+1) (l+1))
    (count : k ≤ width a b) (room : k*width (i+1) (l+1)+x ≤ width (i+1+a) (l+1+b)) :
    k*(2^b * gap (i+1) (l+1) s) ≤ gap (i+1+a) (l+1+b) (k*s+x) :=
  (cell_copies i l s seed a b).gain k x count room

/-- Half the copies fit at the midpoint, independently of the seed offset. -/
theorem midpoint_gap (i l s a b : Nat) (seed : s ≤ width (i+1) (l+1)) :
    (width a b / 2) * (2^b * gap (i+1) (l+1) s) ≤
      gap (i+1+a) (l+1+b) (width (i+1+a) (l+1+b) / 2) := by
  let B := width a b
  let k := B/2
  let w := width (i+1) (l+1)
  let W := width (i+1+a) (l+1+b)
  have c := cell_copies i l s seed a b
  have fit : B*w ≤ W := c.fit
  have twice : 2*k ≤ B := by dsimp [k]; omega
  have cap := Nat.le_trans (Nat.mul_le_mul_right w twice) fit
  rw [Nat.mul_assoc] at cap
  have used : k*s ≤ k*w := Nat.mul_le_mul_left k seed
  have mid : k*s+(W/2-k*s)=W/2 := by omega
  have h := c.gain k (W/2-k*s) (show k ≤ B by omega) (by change k*w+(W/2-k*s) ≤ W; omega)
  rwa [mid] at h

theorem width_pos (i l : Nat) : 0 < width i l := by
  induction i generalizing l with
  | zero => rw [width]; decide
  | succ i lower =>
    cases l with
    | zero => rw [width]; decide
    | succ l => rw [width]; have := lower (l+1); omega

/-- Exactness at one midpoint certifies every offset in each cell
strictly below it in both the peg and level coordinates. -/
theorem smaller_cell_of_exact_midpoint (i l s a b : Nat) (seed : s ≤ width (i+1) (l+1))
    (exactAt : gap (i+1+(a+1)) (l+1+(b+1)) (width (i+1+(a+1)) (l+1+(b+1))/2) = 0) :
    gap (i+1) (l+1) s = 0 := by
  have h := midpoint_gap i l s (a+1) (b+1) seed
  rw [exactAt] at h
  have copies : 2 ≤ width (a+1) (b+1) := by
    rw [width]; have := width_pos (a+1) b; have := width_pos a (b+1); omega
  rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero h) with impossible | inner
  · omega
  · exact (Nat.mul_eq_zero.mp inner).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))

/-- The sum of the offsets and of the savings over groups on 3 through
p pegs. Each group uses the same marginal-cost level l. -/
inductive GroupOffsets (l : Nat) : Nat → Nat → Nat → Prop where
  | three (s : Nat) (room : s ≤ width 0 l) : GroupOffsets l 0 s (gap 0 l s)
  | more {i t d : Nat} (older : GroupOffsets l i t d) (s : Nat) (room : s ≤ width (i+1) l) :
      GroupOffsets l (i+1) (s+t) (gap (i+1) l s+d)

/-- An evacuation budget obtained from the true minimum tower distance. -/
theorem evacuation_at_distance (i j : Nat) :
    ∃ (P Q : Fin (i+3)) (ms : List (Move j (i+3))), P ≠ Q ∧
      Shortest (fun q => q ≠ P ∧ q ≠ Q) (fun _ => P) ms ∧ 2*ms.length+1 ≤ distance i (j+1) := by
  let a : Fin (i+3) := ⟨0,by omega⟩
  let b : Fin (i+3) := ⟨1,by omega⟩
  obtain ⟨xs,hx,ex,price⟩ := (distance_spec i (j+1)).1 a b
  have fail : ¬ TowerLowerBound (j+1) (i+3) (distance i (j+1)+1) := by
    intro lower
    have := lower a b (by simp [a,b,Fin.ext_iff]) xs hx ex
    omega
  obtain ⟨P,Q,ms,ne,best,short⟩ := short_evacuation_of_tower_failure fail
  exact ⟨P,Q,ms,ne,best,by omega⟩

private theorem extend_by_distance {i n u f : Nat} (pos : 0 < u) (old : ChangingPath n (i+2) f) :
    ∃ g, ChangingPath (u+n) (i+3) g ∧ 2*g ≤ 2*f+1+distance i u := by
  cases u with
  | zero => omega
  | succ j =>
    obtain ⟨P,Q,ms,ne,best,price⟩ := evacuation_at_distance i j
    have ev : EvacuationLength j P Q ms.length := ⟨ms,best.legal,best.evacuated,rfl⟩
    exact ⟨_,by simpa only [Nat.add_right_comm] using changing_extend old ne ev,by omega⟩

/-- A genuine essential path with four times its length bounded by
the Frame-Stewart cost plus 2p-1 minus twice the total true tower savings. -/
theorem essential_upper_of_groups {l i e d : Nat} (groups : GroupOffsets (l+1) i e d) :
    ∃ f, ChangingPath (start i (l+2)+e) (i+3) f ∧
      4*f+2*d+1 ≤ cost i (l+2) e+2*(i+3) := by
  induction groups with
  | three s room =>
    have trueBound := (distance_spec _ _).2 _ (cell_plan _ _ _ room).transfer
    obtain ⟨f,path,budget⟩ := extend_by_distance (i := 0) (u := start 0 (l+1)+s)
      (by rw [start]; omega) changing_single
    have comp : cost 0 (l+2) s = 2*cost 0 (l+1) s+1 := by
      have pow := Nat.two_pow_pos (l+1)
      have two : 2^(l+2)*s=2*(2^(l+1)*s) := by rw [Nat.pow_succ 2 (l+1)]; ac_rfl
      simp only [cost,base]
      rw [two,Nat.pow_succ 2 (l+1)]; omega
    refine ⟨f,?_,?_⟩
    · simpa only [start,Nat.add_right_comm] using path
    · rw [comp]; unfold gap; omega
  | @more i t d older s room ih =>
    obtain ⟨a,old,paid⟩ := ih
    have trueBound := (distance_spec _ _).2 _ (cell_plan _ _ _ room).transfer
    obtain ⟨f,path,budget⟩ := extend_by_distance
      (i := i+1) (u := start (i+1) (l+1)+s) (by have := start_positive (i+1) l; omega) old
    refine ⟨f,?_,?_⟩
    · rw [start]
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using path
    · rw [cost_split]
      change 4*f+2*(gap (i+1) (l+1) s+d)+1 ≤ 2*cost (i+1) (l+1) s+cost i (l+2) t+2*(i+1+3)
      have saved : gap (i+1) (l+1) s+distance (i+1) (start (i+1) (l+1)+s)=cost (i+1) (l+1) s :=
        Nat.sub_add_cancel trueBound
      omega

/-- A sharp essential-path lower bound forces the sum of all the
chosen tower savings to vanish. -/
theorem no_savings_of_essential_lower {l i e d G : Nat} (groups : GroupOffsets (l+1) i e d)
    (lower : EssentialLowerBound (start i (l+2)+e) (i+3) G)
    (sharp : cost i (l+2) e+2*(i+3) ≤ 4*G+1) : d=0 := by
  obtain ⟨f,path,upper⟩ := essential_upper_of_groups groups
  have := path.lower_le (⟨0,by omega⟩ : Fin (i+3)) lower
  omega

private theorem offsets_cover (l i e : Nat) (room : e ≤ width i (l+1)) :
    ∃ d, GroupOffsets l i e d := by
  induction i generalizing e with
  | zero => exact ⟨_,.three e (by simpa only [width] using room)⟩
  | succ i smaller =>
    let s := min e (width (i+1) l)
    let t := e-s
    have ht : t ≤ width i (l+1) := by rw [width] at room; dsimp [t,s]; omega
    obtain ⟨d,old⟩ := smaller t ht
    have sum : s+t=e := by dsimp [s,t]; omega
    exact ⟨_,sum ▸ GroupOffsets.more old s (Nat.min_le_right ..)⟩

theorem essential_frame_upper (i l e : Nat) (room : e ≤ width i (l+2)) :
    ∃ f, ChangingPath (start i (l+2)+e) (i+3) f ∧ 4*f+1 ≤ cost i (l+2) e+2*(i+3) := by
  obtain ⟨d,groups⟩ := offsets_cover (l+1) i e room
  obtain ⟨f,path,upper⟩ := essential_upper_of_groups groups
  exact ⟨f,path,by omega⟩

theorem early_levels (i : Nat) :
    start i 1=1 ∧ base i 1=1 ∧ start i 2=i+2 ∧ base i 2=2*i+3 ∧
    start i 3=IntervalBound.tri (i+2) ∧ base i 3+2*(i+3)=4*start i 3+1 := by
  induction i with
  | zero => simp [start,base,IntervalBound.tri]
  | succ i ih =>
    obtain ⟨s1,c1,s2,c2,s3,c3⟩ := ih
    have nextS : start (i+1) 1=1 := by rw [start,start,s1]
    have nextC : base (i+1) 1=1 := by rw [base,base,c1]
    have nextS2 : start (i+1) 2=i+1+2 := by rw [start,nextS,s2]; omega
    have nextC2 : base (i+1) 2=2*(i+1)+3 := by rw [base,nextC,c2]; omega
    refine ⟨nextS,nextC,nextS2,nextC2,?_,?_⟩
    · rw [start,nextS2,s3]
      change (i+1+2)+IntervalBound.tri (i+2)=IntervalBound.tri ((i+2)+1)
      calc
        _ = IntervalBound.tri (i+2)+(i+2)+1 := by omega
        _ = _ := (IntervalBound.tri_succ (i+2)).symm
    · rw [base,start,nextC2,nextS2]
      change 2*(2*(i+1)+3)+base i 3+2*(i+1+3)=4*((i+1+2)+start i 3)+1
      omega

/-- Every tower-size cell from p-1 to p(p-1)/2 has essential cost n. -/
theorem essential_level_two (i e : Nat) (room : e ≤ width i 2) :
    let n := start i 2+e
    EssentialLowerBound n (i+3) n ∧ ChangingPath n (i+3) n := by
  obtain ⟨_,_,s,c,_,_⟩ := early_levels i
  obtain ⟨f,path,upper⟩ := essential_frame_upper i 0 e room
  change 4*f+1 ≤ base i 2+4*e+2*(i+3) at upper
  have lo := Grosu.disk_count (start i 2+e) (i+3)
  have pay := path.lower_le (⟨0,by omega⟩ : Fin (i+3)) lo
  have eq : f=start i 2+e := by omega
  exact ⟨lo,eq ▸ path⟩

/-- From p(p-1)/2 to C(p+1,3), the exact cost is 2n-p(p-1)/2. -/
theorem essential_level_three (i e : Nat) (room : e ≤ width i 3) :
    let n := start i 3+e
    let g := start i 3+2*e
    EssentialLowerBound n (i+3) g ∧ ChangingPath n (i+3) g := by
  obtain ⟨_,_,_,_,size,intercept⟩ := early_levels i
  obtain ⟨f,path,upper⟩ := essential_frame_upper i 1 e room
  change 4*f+1 ≤ base i 3+8*e+2*(i+3) at upper
  have lo := Grosu.twice_minus_pairs (start i 3+e) (i+2)
  rw [show 2*(start i 3+e)-IntervalBound.tri (i+2)=start i 3+2*e by omega] at lo
  have pay := path.lower_le (⟨0,by omega⟩ : Fin (i+3)) lo
  have eq : f=start i 3+2*e := by omega
  exact ⟨lo,eq ▸ path⟩

/-- Select one tower group at any given offset and leave all the other
groups at their cell starts. -/
theorem tower_of_sharp_essential (i l s G : Nat) (room : s ≤ width i (l+1))
    (lower : EssentialLowerBound (start i (l+2)+s) (i+3) G)
    (sharp : cost i (l+2) s+2*(i+3) ≤ 4*G+1) :
    distance i (start i (l+1)+s) = cost i (l+1) s := by
  have groups : ∃ d, GroupOffsets (l+1) i s (gap i (l+1) s+d) := by
    cases i with
    | zero => exact ⟨0,by simpa using GroupOffsets.three s room⟩
    | succ i =>
      obtain ⟨d,old⟩ := offsets_cover (l+1) i 0 (Nat.zero_le _)
      exact ⟨d,by simpa only [Nat.add_zero] using GroupOffsets.more old s room⟩
  obtain ⟨d,data⟩ := groups
  have zero := no_savings_of_essential_lower data lower sharp
  have budget := (distance_spec _ _).2 _ (cell_plan _ _ _ room).transfer
  unfold gap at zero; omega

theorem next_start (i l : Nat) : start i (l+1) = start i l + width i l := by
  induction i generalizing l with
  | zero => simp [start,width]
  | succ i smaller =>
    induction l with
    | zero => simp [start,width,(early_levels i).1]
    | succ l previous =>
      have right := smaller (l+1)
      rw [start,width]
      change start (i+1) (l+1)+start i ((l+1)+1) =
        start (i+1) (l+1)+(width (i+1) l+width i (l+1))
      rw [right]
      have split : start (i+1) (l+1)=start (i+1) l+start i (l+1) := by rw [start]
      omega

private theorem width_mono (i l : Nat) : width i l ≤ width i (l+1) := by
  cases i with
  | zero => simp [width]
  | succ i =>
    have step : width (i+1) (l+1)=width (i+1) l+width i (l+1) := by rw [width]
    rw [step]; omega

/-- True distances equal the optimal split cost through C(p,2) disks,
uniformly in p. The conclusion supplies the Frame-Stewart level and its offset. -/
theorem optimal_through_pairs (i n : Nat) (room : n ≤ IntervalBound.tri (i+2)) :
    ∃ l e, n=start i l+e ∧ e ≤ width i l ∧ distance i n=cost i l e := by
  obtain ⟨s1,c1,s2,c2,s3,c3⟩ := early_levels i
  by_cases empty : n=0
  · subst n
    have sz : start i 0=0 := by cases i <;> rw [start]
    have price : cost i 0 0=0 := by cases i <;> simp [cost,base]
    refine ⟨0,0,by simp [sz],Nat.zero_le _,?_⟩
    rw [price]; exact Nat.eq_zero_of_le_zero ((distance_spec i 0).2 0 (empty_tower i))
  by_cases low : n ≤ start i 2
  · let e := n-start i 1
    have eq : n=start i 1+e := by dsimp [e]; omega
    have fit : e ≤ width i 1 := by
      have step : start i 2=start i 1+width i 1 := next_start i 1
      omega
    refine ⟨1,e,eq,fit,?_⟩
    rw [eq]
    apply tower_of_sharp_essential i 0 e (start i 2+e) fit
      (essential_level_two i e (Nat.le_trans fit (width_mono i 1))).1
    change base i 2+4*e+2*(i+3) ≤ 4*(start i 2+e)+1
    omega
  · let e := n-start i 2
    have eq : n=start i 2+e := by dsimp [e]; omega
    have fit : e ≤ width i 2 := by
      have step : start i 3=start i 2+width i 2 := next_start i 2
      omega
    refine ⟨2,e,eq,fit,?_⟩
    rw [eq]
    apply tower_of_sharp_essential i 1 e (start i 3+2*e) fit
      (essential_level_three i e (Nat.le_trans fit (width_mono i 2))).1
    change base i 3+8*e+2*(i+3) ≤ 4*(start i 3+2*e)+1
    omega

theorem five_peg_27_of_essential_42 (lower : EssentialLowerBound 42 5 146) :
    TowerLowerBound 27 5 223 := by
  have groups : GroupOffsets 4 2 7 (gap 2 4 7+(gap 1 4 0+gap 0 4 0)) :=
    GroupOffsets.more (GroupOffsets.more (GroupOffsets.three 0 (Nat.zero_le _)) 0 (Nat.zero_le _)) 7
      (by change 7 ≤ width 2 4; simp [width])
  have zero := no_savings_of_essential_lower (l := 3) (G := 146) groups
    (by change EssentialLowerBound (start 2 5+7) 5 146; simpa [start] using lower)
    (by change cost 2 5 7+10 ≤ 585; simp [cost,base])
  have h : gap 2 4 7=0 := by omega
  unfold gap at h
  simp only [show cost 2 4 7=223 by simp [cost,base], show start 2 4=20 by simp [start]] at h
  have bound := tower_lower 2 27
  intro a b ne ms legal last
  have := bound a b ne ms legal last
  change 223-distance 2 27=0 at h
  omega

theorem essential_42_lower (metric : Grosu.BouschDistance) : EssentialLowerBound 42 5 84 := by
  have left : EssentialLowerBound 26 5 42 := Grosu.twice_minus_pairs 26 4
  have right := Grosu.four_essential_of_bousch metric 16 (by decide)
  have cost : frameFour 16=161 := FrameLevels.four_level 5 1 (by decide)
  rw [cost] at right
  exact Grosu.split_essential left right (by decide) (by decide)

theorem essential_42_upper : ChangingPath 42 5 146 := by
  obtain ⟨f,path,price⟩ := essential_frame_upper 2 3 7 (by change 7 ≤ width 2 5; simp [width])
  change 4*f+1 ≤ cost 2 5 7+10 at price
  rw [show cost 2 5 7=575 by simp [cost,base]] at price
  change ChangingPath (start 2 5+7) 5 f at path
  rw [show start 2 5=35 by simp [start]] at path
  intro hole
  obtain ⟨c,d,empty,moved,reach⟩ := path hole
  exact ⟨c,d,empty,moved,reach.weaken (by omega)⟩

end Hanoi.Propagation

end ModHanoiPropagation

section ModHanoiReplay

/-! Edge words of legal Hanoi paths. A replay can reverse individual edges
and change disk ranks, but it must keep the order of the selected letters. -/
namespace Hanoi.Replay
open Essential

variable {n p r m j : Nat}

abbrev Edge (p : Nat) := Fin p × Fin p
abbrev Word (p : Nat) := List (Edge p)

def edge (a b : Fin p) : Edge p := if a < b then (a,b) else (b,a)

theorem edge_symm (a b : Fin p) : edge a b = edge b a := by
  unfold edge
  split <;> split <;> first | rfl | (congr 1 <;> omega)

theorem edge_clear {a b s t x : Fin p} (e : edge a b = edge s t)
    (h : x ≠ a ∧ x ≠ b) : x ≠ s ∧ x ≠ t := by
  unfold edge at e
  split at e <;> split at e <;> simp only [Prod.mk.injEq] at e <;> omega

def word (c : Board n p) : List (Move n p) → Word p
  | [] => []
  | a::xs => edge (c a.1) a.2 :: word (place c a.1 a.2) xs

/-- Letters used by disks of rank at least r, with sources read from the
original trajectory. -/
def high (r : Nat) (c : Board n p) : List (Move n p) → Word p
  | [] => []
  | a::xs =>
    let w := high r (place c a.1 a.2) xs
    if a.1.val < r then w else edge (c a.1) a.2 :: w

def Avoids (u : Fin p) (w : Word p) : Prop :=
  ∀ e ∈ w, e.1 ≠ u ∧ e.2 ≠ u

def Plays (j : Nat) (w : Word p) : Prop :=
  ∃ (c : Board j p) (xs : List (Move j p)), LegalPath c xs ∧
    (∀ i, Visits xs i) ∧ word c xs = w

@[simp] theorem length_word (c : Board n p) (xs : List (Move n p)) :
    (word c xs).length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp [word,ih]

theorem word_append (c : Board n p) (xs ys : List (Move n p)) :
    word c (xs++ys) = word c xs ++ word (run c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp [word,run,ih]

theorem visits_cons (x : Move n p) (xs : List (Move n p)) (i : Fin n) :
    Visits (x::xs) i ↔ x.1 = i ∨ Visits xs i := by
  simp [Visits]

theorem visits_append (xs ys : List (Move n p)) (i : Fin n) :
    Visits (xs++ys) i ↔ Visits xs i ∨ Visits ys i := by
  simp only [Visits, List.mem_append, or_and_right, exists_or]

theorem undo (c : Board n p) (a : Move n p) (step : Legal c a) :
    Legal (place c a.1 a.2) (a.1, c a.1) ∧
    place (place c a.1 a.2) a.1 (c a.1) = c := by
  obtain ⟨i,dst⟩ := a
  refine ⟨⟨by simpa [place] using Ne.symm step.1, ?_⟩, ?_⟩
  · intro k hk
    change k < i at hk
    simpa [place,Fin.ne_of_lt hk] using (step.2 k hk).symm
  · funext k
    by_cases h : k=i <;> simp [place,h]

theorem backwards (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    ∃ ys, LegalPath (run c xs) ys ∧ run (run c xs) ys = c ∧
      word (run c xs) ys = (word c xs).reverse ∧ ∀ i, Visits ys i ↔ Visits xs i := by
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,rfl,fun _ => Iff.rfl⟩
  | cons a xs ih =>
    obtain ⟨ys,ly,last,letters,seen⟩ := ih _ leg.2
    obtain ⟨back,restore⟩ := undo c a leg.1
    refine ⟨ys ++ [(a.1,c a.1)],(legalPath_append ..).mpr ⟨ly,?_⟩,?_,?_,?_⟩
    · rw [show run c (a::xs) = run (place c a.1 a.2) xs from rfl,last]
      exact ⟨back,trivial⟩
    · simpa only [run_append, run, last] using restore
    · simp only [word_append,run,word,letters,last,List.reverse_cons]
      simp [place,edge_symm (c a.1) a.2]
    · intro i
      rw [visits_append,seen, visits_cons]
      simp [Visits, or_comm]

theorem Plays.reverse {w : Word p} (h : Plays j w) : Plays j w.reverse := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  obtain ⟨ys,hy,_,e,v⟩ := backwards c xs hx
  exact ⟨_,ys,hy,fun i => (v i).mpr (all i),e⟩

/-- During a path a stationary small disk locks its peg against every
move of rank at least r. -/
theorem locked (s : Fin n) (lt : s.val ≤ r) (c : Board n p)
    (xs : List (Move n p)) (leg : LegalPath c xs) (fix : ¬ Visits xs s) :
    Avoids (c s) (high r c xs) := by
  induction xs generalizing c with
  | nil => simp [Avoids,high]
  | cons a xs ih =>
    rw [visits_cons] at fix
    have ne : s ≠ a.1 := fun h => fix (.inl h.symm)
    have tail := ih _ leg.2 (fun h => fix (.inr h))
    rw [show place c a.1 a.2 s = c s by simp [place,ne]] at tail
    simp only [high]
    split
    · exact tail
    · intro e he
      rcases List.mem_cons.mp he with rfl | h
      · have ok : c s ≠ c a.1 ∧ c s ≠ a.2 := leg.1.2 s (show s < a.1 by omega)
        unfold edge
        split <;> simp only <;> omega
      · exact tail e h

def stack (c : Board r p) (v : Board m p) : Board (r+m) p :=
  fun i => Fin.addCases (motive := fun _ => Fin p) c v i

@[simp] theorem stack_left (c : Board r p) (v : Board m p) (i : Fin r) :
    stack c v (i.castAdd m) = c i := Fin.addCases_left (motive := fun _ => Fin p) i

@[simp] theorem stack_right (c : Board r p) (v : Board m p) (i : Fin m) :
    stack c v (Fin.natAdd r i) = v i := Fin.addCases_right (motive := fun _ => Fin p) i

def lower (c : Board (r+m) p) : Board r p := fun i => c (i.castAdd m)
def upper (c : Board (r+m) p) : Board m p := fun i => c (Fin.natAdd r i)

theorem stack_lower_upper (c : Board (r+m) p) : stack (lower c) (upper c) = c := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [lower]
  | right i => simp [upper]

theorem place_left (c : Board r p) (v : Board m p) (i : Fin r) (b : Fin p) :
    place (stack c v) (i.castAdd m) b = stack (place c i b) v := by
  funext k
  induction k using Fin.addCases with
  | left k =>
    have eq : k.castAdd m = i.castAdd m ↔ k = i := by simp [Fin.ext_iff]
    simp [place,eq]
  | right k =>
    have ne : Fin.natAdd r k ≠ i.castAdd m := by simp [Fin.ext_iff]; omega
    simp [place,ne]

theorem place_right (c : Board r p) (v : Board m p) (i : Fin m) (b : Fin p) :
    place (stack c v) (Fin.natAdd r i) b = stack c (place v i b) := by
  funext k
  induction k using Fin.addCases with
  | right k =>
    have eq : Fin.natAdd r k = Fin.natAdd r i ↔ k = i := by simp [Fin.ext_iff]
    simp [place,eq]
  | left k =>
    have ne : k.castAdd m ≠ Fin.natAdd r i := by simp [Fin.ext_iff]; omega
    simp [place,ne]

theorem legal_left (c : Board r p) (v : Board m p) (i : Fin r) (b : Fin p) :
    Legal (stack c v) (i.castAdd m,b) ↔ Legal c (i,b) := by
  simp only [Legal,stack_left]
  constructor
  · rintro ⟨ne,h⟩
    exact ⟨ne,fun t ht => by simpa using h (t.castAdd m) ht⟩
  · rintro ⟨ne,h⟩
    refine ⟨ne,?_⟩
    intro t
    induction t using Fin.addCases with
    | left t => simpa [Fin.lt_def] using (h t)
    | right t => simp [Fin.lt_def]; omega

theorem legal_right (c : Board r p) (v : Board m p) (i : Fin m) (b : Fin p) :
    Legal (stack c v) (Fin.natAdd r i,b) ↔
      Legal v (i,b) ∧ ∀ t, c t ≠ v i ∧ c t ≠ b := by
  simp only [Legal,stack_right]
  constructor
  · rintro ⟨ne,h⟩
    refine ⟨⟨ne,fun t ht => ?_⟩,fun t => ?_⟩
    · simpa using h (Fin.natAdd r t) (by simpa [Fin.lt_def] using ht)
    · simpa using h (t.castAdd m) (by simp [Fin.lt_def]; omega)
  · rintro ⟨⟨ne,h⟩,clear⟩
    refine ⟨ne,?_⟩
    intro t
    induction t using Fin.addCases with
    | left t => intro _; simpa using clear t
    | right t => simpa [Fin.lt_def] using h t

theorem project (c : Board r p) (d : Board m p)
    (xs : List (Move (r+m) p)) (leg : LegalPath (stack c d) xs) :
    ∃ ys : List (Move m p), LegalPath d ys ∧ word d ys = high r (stack c d) xs ∧
      ∀ i, Visits xs (Fin.natAdd r i) → Visits ys i := by
  induction xs generalizing c d with
  | nil => exact ⟨[],trivial,rfl,fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    obtain ⟨i,b⟩ := a
    simp only [LegalPath] at leg
    induction i using Fin.addCases with
    | left i =>
      rw [place_left] at leg
      obtain ⟨ys,hy,e,h⟩ := ih _ _ leg.2
      refine ⟨ys,hy,by simp [high,place_left,e],?_⟩
      intro t vi
      rcases (visits_cons ..).mp vi with bad | v
      · simp [Fin.ext_iff] at bad; omega
      · exact h t v
    | right i =>
      rw [place_right,legal_right] at leg
      obtain ⟨ys,hy,e,h⟩ := ih _ _ leg.2
      refine ⟨(i,b)::ys,⟨leg.1.1,hy⟩,by simp [word,high,place_right,e, Nat.not_lt_of_le (Nat.le_add_right r i.val)],?_⟩
      intro t vi
      rw [visits_cons] at vi ⊢
      exact vi.imp (by simp [Fin.ext_iff]) (h t)

/-- Substitute an independent replay for an ordered selection of the large
letters, keeping every low move. The two visit implications make the result
usable on incomplete paths too. -/
theorem substitute (c : Board r p) (d : Board m p) (xs : List (Move (r+m) p))
    (v : Board j p) (ys : List (Move j p))
    (leg : LegalPath (stack c d) xs) (ly : LegalPath v ys)
    (sub : (word v ys).Sublist (high r (stack c d) xs)) :
    ∃ zs : List (Move (r+j) p), LegalPath (stack c v) zs ∧
      (word (stack c v) zs).Sublist (word (stack c d) xs) ∧
      zs.length + (high r (stack c d) xs).length = xs.length + ys.length ∧
      (∀ i : Fin r, Visits xs (i.castAdd m) → Visits zs (i.castAdd j)) ∧
      (∀ i : Fin j, Visits ys i → Visits zs (Fin.natAdd r i)) := by
  induction xs generalizing c d v ys with
  | nil =>
    have len := sub.length_le
    simp [high] at len
    subst ys
    exact ⟨[],trivial,.refl _,rfl,fun _ h => by simp [Visits] at h,fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    obtain ⟨i,b⟩ := a
    simp only [LegalPath] at leg
    induction i using Fin.addCases with
    | left i =>
      rw [place_left,legal_left] at leg
      simp [high,place_left] at sub
      obtain ⟨zs,hz,w,len,lo,hi⟩ := ih _ _ _ _ leg.2 ly sub
      refine ⟨(i.castAdd j,b)::zs,?_,?_,?_,?_,?_⟩
      · simpa only [LegalPath,legal_left,place_left] using And.intro leg.1 hz
      · simp only [word,stack_left,place_left]
        exact .cons_cons _ w
      · simp [high,place_left]; omega
      · intro t h
        rw [visits_cons] at h ⊢
        exact h.imp (by simp [Fin.ext_iff]) (lo t)
      · intro t h
        exact (visits_cons ..).mpr (.inr (hi t h))
    | right i =>
      rw [place_right,legal_right] at leg
      have no : ¬ (Fin.natAdd r i).val < r := by simp
      simp only [high,no,ite_false,place_right,stack_right] at sub
      have skip (t : Fin r) (h : Visits ((Fin.natAdd r i,b)::xs) (t.castAdd m)) :
          Visits xs (t.castAdd m) := by
        rcases (visits_cons ..).mp h with bad | h
        · simp [Fin.ext_iff] at bad; omega
        · exact h
      rcases List.sublist_cons_iff.mp sub with tail | ⟨rest,eq,tail⟩
      · obtain ⟨zs,hz,w,len,lo,hi⟩ := ih _ _ _ _ leg.2 ly tail
        refine ⟨zs,hz,?_,?_,fun t h => lo t (skip t h),hi⟩
        · simp only [word,stack_right,place_right]
          exact .cons _ w
        · simp only [high,no,ite_false,place_right,List.length_cons]; omega
      · cases ys with
        | nil => simp [word] at eq
        | cons a ys =>
          obtain ⟨k,toPeg⟩ := a
          simp only [word,List.cons.injEq] at eq
          rw [← eq.2] at tail
          obtain ⟨zs,hz,w,len,lo,hi⟩ := ih _ _ _ _ leg.2 ly.2 tail
          refine ⟨(Fin.natAdd r k,toPeg)::zs,?_,?_,?_,?_,?_⟩
          · simp only [LegalPath,legal_right,place_right]
            exact ⟨⟨ly.1,fun t => edge_clear eq.1.symm (leg.1.2 t)⟩,hz⟩
          · simp only [word,stack_right,place_right,eq.1]
            exact .cons_cons _ w
          · simp only [high,no,ite_false,place_right,List.length_cons]; omega
          · intro t h
            exact (visits_cons ..).mpr (.inr (lo t (skip t h)))
          · intro t h
            rw [visits_cons] at h ⊢
            exact h.imp (fun e => congrArg (Fin.natAdd r) e) (hi t)


theorem projectUpper (r : Nat) (c : Board (r+m) p)
    (xs : List (Move (r+m) p)) (leg : LegalPath c xs) :
    ∃ ys : List (Move m p), LegalPath (upper c) ys ∧ word (upper c) ys = high r c xs ∧
      ∀ i, Visits xs (Fin.natAdd r i) → Visits ys i := by
  have a := project (lower c) (upper c) xs (by rwa [stack_lower_upper])
  rwa [stack_lower_upper] at a

theorem reinsert (r : Nat) (c : Board (r+m) p) (xs : List (Move (r+m) p))
    (leg : LegalPath c xs) (cover : GrosuCut.Covers r xs)
    {V : Word p} (sub : V.Sublist (high r c xs)) (play : Plays j V) :
    ∃ W : Word p, Plays (r+j) W ∧ W.Sublist (word c xs) ∧
      W.length + (high r c xs).length = xs.length + V.length := by
  obtain ⟨v,ys,ly,all,rfl⟩ := play
  have a := substitute (lower c) (upper c) xs v ys (by rwa [stack_lower_upper]) ly
    (by rwa [stack_lower_upper])
  rw [stack_lower_upper] at a
  obtain ⟨zs,hz,w,len,lo,hi⟩ := a
  refine ⟨_,⟨_,zs,hz,?_,rfl⟩,w,by simpa⟩
  intro i
  induction i using Fin.addCases with
  | left i => exact lo i (cover _ i.isLt)
  | right i => exact hi i (all i)

end Hanoi.Replay

end ModHanoiReplay

section ModHanoiReplayCut

/-! A cut for simultaneous essential replays. The central move, if any, is
included in both outward paths. This makes every low disk active on both
sides and costs at most one extra letter. -/
namespace Hanoi.Replay
open Essential GrosuCut

variable {n p r : Nat} {w : Word p}

/-- The two arms are oriented away from the cut. The left arm is read
backwards in the original word. Only the upper boards must agree. -/
structure Fork (n : Nat) (w : Word p) where
  low : Nat
  bound : low ≤ n
  u : Board n p
  v : Board n p
  xs : List (Move n p)
  ys : List (Move n p)
  P : Fin p
  Q : Fin p
  diff : P ≠ Q
  left : LegalPath u xs
  right : LegalPath v ys
  loL : Covers low xs
  loR : Covers low ys
  seen : ∀ i, Visits xs i ∨ Visits ys i
  common : ∀ i : Fin n, low ≤ i.val → u i = v i
  offL : Avoids P (high low u xs)
  offR : Avoids Q (high low v ys)
  pre : (word u xs).reverse <+: w
  suf : word v ys <:+ w
  len : xs.length + ys.length ≤ w.length + 1

def Fork.flip (f : Fork n w) : Fork n w.reverse :=
  ⟨f.low, f.bound, f.v, f.u, f.ys, f.xs, f.Q, f.P, f.diff.symm,
   f.right, f.left, f.loR, f.loL, fun i => (f.seen i).symm,
   fun i h => (f.common i h).symm, f.offR, f.offL, f.suf.reverse,
   by simpa using f.pre.reverse, by rw [List.length_reverse,Nat.add_comm]; exact f.len⟩

theorem Avoids.sub {t : Word p} {P : Fin p} (h : Avoids P w) (inc : t.Sublist w) : Avoids P t :=
  fun e he => h e (inc.subset he)

theorem Avoids.step {P a b : Fin p} (h : Avoids P (edge a b::w)) :
    (a ≠ P ∧ b ≠ P) ∧ Avoids P w := by
  have hh := h _ List.mem_cons_self
  refine ⟨?_,fun e he => h e (List.mem_cons_of_mem _ he)⟩
  unfold edge at hh
  split at hh <;> simp only at hh <;> omega

theorem Avoids.start {P : Fin p} {c : Board n p} {xs : List (Move n p)}
    (h : Avoids P (word c xs)) {i : Fin n} (v : Visits xs i) : c i ≠ P := by
  induction xs generalizing c with
  | nil => simp [Visits] at v
  | cons a xs ih =>
    rw [word] at h
    by_cases eq : i = a.1
    · exact eq.symm ▸ h.step.1.1
    · have a' := ih h.step.2 (((visits_cons ..).mp v).resolve_left (Ne.symm eq))
      simpa [place,eq] using a'

theorem high_sub (r : Nat) (c : Board n p) (xs : List (Move n p)) :
    (high r c xs).Sublist (word c xs) := by
  induction xs generalizing c with
  | nil => exact .refl _
  | cons a xs ih =>
    simp only [high,word]
    split
    · exact .cons _ (ih _)
    · exact .cons_cons _ (ih _)

/-- A fixed end of an outward arm, including the exact board at
which its moves start. An empty block can prescribe just the endpoint. -/
structure EndBlock (n p : Nat) where
  atStart : Board n p
  moves : List (Move n p)

def EndBlock.Marks (L : EndBlock n p) (c : Board n p) (xs : List (Move n p)) :=
  ∃ before, xs = before ++ L.moves ∧ run c before = L.atStart

variable {L R : EndBlock n p}

theorem EndBlock.Marks.push {c : Board n p} {xs : List (Move n p)} {a : Move n p}
    (h : L.Marks c xs) (step : Legal c a) :
    L.Marks (place c a.1 a.2) ((a.1,c a.1)::xs) := by
  obtain ⟨us,rfl,e⟩ := h
  exact ⟨(a.1,c a.1)::us,rfl,by rw [run,(undo c a step).2]; exact e⟩

theorem EndBlock.Marks.pop {c : Board n p} {xs : List (Move n p)} {a : Move n p}
    (h : L.Marks c (a::xs)) (room : L.moves.length ≤ xs.length) :
    L.Marks (place c a.1 a.2) xs := by
  obtain ⟨us,e,r⟩ := h
  cases us with
  | nil =>
    have := congrArg List.length e
    simp only [List.length_cons,List.nil_append] at this
    omega
  | cons b us =>
    rw [List.cons_append] at e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨us,rfl,r⟩

/- The two budgets bound the arms separately. At a budget boundary
the opposite word must avoid some peg, so the cut can stop there. -/
private def Fits (n : Nat) (L R : EndBlock n p) (w : Word p) (u v : Nat) : Prop :=
  ∃ f : Fork n w, f.xs.length ≤ u ∧ f.ys.length ≤ v ∧ L.Marks f.u f.xs ∧ R.Marks f.v f.ys

variable {u v : Nat}

private structure Join (L R : EndBlock n p) (w : Word p) (r : Nat) (c : Board n p)
    (xs ys : List (Move n p)) : Prop where
  left : LegalPath c xs
  right : LegalPath c ys
  loL : Covers r xs
  loR : Covers r ys
  seen : ∀ i, Visits xs i ∨ Visits ys i
  eq : (word c xs).reverse ++ word c ys = w
  markL : L.Marks c xs
  markR : R.Marks c ys

variable {c : Board n p} {xs ys : List (Move n p)}

private theorem Join.swap (h : Join L R w r c xs ys) : Join R L w.reverse r c ys xs :=
  ⟨h.right,h.left,h.loR,h.loL,fun i => (h.seen i).symm, by simp [← h.eq],h.markR,h.markL⟩

private theorem Join.finish (h : Join L R w r c xs ys) (hu : xs.length ≤ u) (hv : ys.length ≤ v) (hr : r ≤ n)
    {P Q : Fin p} (ne : P ≠ Q) (a : Avoids P (high r c xs)) (b : Avoids Q (high r c ys)) :
    Fits n L R w u v := by
  refine ⟨⟨r,hr,c,c,xs,ys,P,Q,ne,h.left,h.right,h.loL,h.loR,h.seen,
    fun _ _ => rfl,a,b,?_,?_,?_⟩,hu,hv,h.markL,h.markR⟩
  · rw [← h.eq]; exact List.prefix_append ..
  · rw [← h.eq]; exact List.suffix_append ..
  · simp [← h.eq]

private def Possible (n : Nat) (L R : EndBlock n p) (w : Word p) (u v r : Nat) : Prop :=
  ∃ c : Board n p, ∃ xs ys, Join L R w r c xs ys ∧ xs.length ≤ u ∧ ys.length ≤ v

private theorem maximal {r : Nat} (hr : r ≤ n) (a : Possible n L R w u v r) :
    ∃ t, t ≤ n ∧ Possible n L R w u v t ∧ (t < n → ¬Possible n L R w u v (t+1)) := by
  by_cases improve : r < n ∧ Possible n L R w u v (r+1)
  · exact maximal (r := r+1) (by omega) improve.2
  · exact ⟨r,hr,a,fun lt b => improve ⟨lt,b⟩⟩
termination_by n-r

private theorem grow {b : Fin n} (hb : b.val = r) (h : Covers r xs)
    (v : Visits xs b) : Covers (r+1) xs := by
  intro i hi
  by_cases e : i = b
  · exact e.symm ▸ v
  · exact h i (by omega)

private theorem not_both (h : Join L R w r c xs ys) (hu : xs.length ≤ u) (hv : ys.length ≤ v) (no : ¬Possible n L R w u v (r+1))
    (b : Fin n) (hb : b.val = r) (a : Visits xs b) (d : Visits ys b) : False :=
  no ⟨c,xs,ys,{ h with loL := grow hb h.loL a, loR := grow hb h.loR d },hu,hv⟩

private theorem Join.slide {a : Move n p} (h : Join L R w r c xs (a::ys))
    (tail : Covers r ys) (room : R.moves.length ≤ ys.length) : Join L R w r (place c a.1 a.2) ((a.1,c a.1)::xs) ys := by
  obtain ⟨step,restore⟩ := undo c a h.right.1
  refine ⟨⟨step,by rw [restore]; exact h.left⟩,h.right.2,
    fun i hi => (visits_cons ..).mpr (.inr (h.loL i hi)),tail,?_,?_,h.markL.push h.right.1,h.markR.pop room⟩
  · intro i
    have v := h.seen i
    rw [visits_cons] at v ⊢
    exact v.elim (fun l => .inl (.inr l)) (fun t => t.elim (fun e => .inl (.inl e)) Or.inr)
  · simp only [← h.eq,word,restore,List.reverse_cons,List.append_assoc,List.singleton_append]
    simp [place,edge_symm (c a.1) a.2]

private theorem center {a : Move n p} (h : Join L R w r c xs (a::ys))
    (hu : xs.length < u) (hv : (a::ys).length ≤ v)
    (no : ¬Possible n L R w u v (r+1)) (tail : Covers r ys)
    (room : R.moves.length ≤ ys.length) (ha : a.1.val = r) (fix : ¬Visits xs a.1) : Fits n L R w u v := by
  have s := h.slide tail room
  have v : Visits ((a.1,c a.1)::xs) a.1 := (visits_cons ..).mpr (.inl rfl)
  have v' : Visits (a::ys) a.1 := (visits_cons ..).mpr (.inl rfl)
  have fixed : ¬Visits ys a.1 := not_both s (show ((a.1,c a.1)::xs).length ≤ u from hu)
    (Nat.le_trans (by simp) hv) no a.1 ha v
  refine ⟨⟨r+1,by omega,_,_,_,_,_,_,h.right.1.1,s.left,h.right,
    grow ha s.loL v,grow ha h.loR v',?_,?_,?_,?_,?_,?_,?_⟩,hu,hv,s.markL,h.markR⟩
  · intro i
    exact (h.seen i).imp (fun l => (visits_cons ..).mpr (.inr l)) id
  · intro i hi
    simp [place,show i ≠ a.1 by omega]
  · have restore := (undo c a h.right.1).2
    simp only [high,ite_eq_left (show a.1.val < r+1 by omega),restore]
    exact locked _ (by omega) _ _ h.left fix
  · have off := locked a.1 (show a.1.val ≤ r+1 by omega) _ _ h.right.2 fixed
    rw [show place c a.1 a.2 a.1 = a.2 by simp [place]] at off
    simpa only [high,ite_eq_left (show a.1.val < r+1 by omega)] using off
  · rw [← s.eq]; exact List.prefix_append ..
  · rw [← h.eq]; exact List.suffix_append ..
  · simp [← h.eq,Nat.add_comm,Nat.add_left_comm]

private theorem lastLow {a : Move n p} (h : Join L R w r c xs (a::ys))
    (hu : xs.length ≤ u) (hv : (a::ys).length ≤ v)
    (b : Fin n) (hb : b.val = r) (fix : ¬Visits xs b) (miss : ¬Covers r ys) :
    Fits n L R w u v := by
  have crit : a.1.val < r ∧ ¬Visits ys a.1 := by
    apply Classical.byContradiction
    intro fail
    apply miss
    intro i hi
    rcases (visits_cons ..).mp (h.loR i hi) with e | v
    · subst i; exact Classical.byContradiction (fun nv => fail ⟨hi,nv⟩)
    · exact v
  have vb : Visits ys b := by
    rcases (visits_cons ..).mp ((h.seen b).resolve_left fix) with e | v
    · omega
    · exact v
  have ne : c b ≠ a.2 := by
    have bar := barrier a.1 b (by omega) _ _ h.right.2 crit.2
    intro eq
    exact bar.1 (by simp [place,show b ≠ a.1 by omega,eq]) vb
  apply h.finish hu hv (by omega) ne (locked b (by omega) _ _ h.left fix)
  have off := locked a.1 (show a.1.val ≤ r by omega) _ _ h.right.2 crit.2
  rw [show place c a.1 a.2 a.1 = a.2 by simp [place]] at off
  simpa only [high,ite_eq_left crit.1] using off

private theorem seek (h : Join L R w r c xs ys) (no : ¬Possible n L R w u v (r+1))
    (limit : R.moves.length + u ≤ w.length)
    (bound : ∀ A B : Word p, A ++ B = w → A.length = u → ∃ P, Avoids P B)
    (hu : xs.length ≤ u) (hv : ys.length ≤ v)
    (b : Fin n) (hb : b.val = r) (fix : ¬Visits xs b) : Fits n L R w u v := by
  induction ys generalizing c xs with
  | nil => simpa [Visits] using (h.seen b).resolve_left fix
  | cons a ys ih =>
    by_cases full : xs.length = u
    · obtain ⟨P,off⟩ := bound _ _ h.eq (by simpa using full)
      have ne := off.start ((h.seen b).resolve_left fix)
      exact h.finish hu hv (by omega) ne (locked b (by omega) _ _ h.left fix)
        (off.sub (high_sub ..))
    have room : R.moves.length ≤ ys.length := by
      have len := congrArg List.length h.eq
      simp only [List.length_append,List.length_reverse,length_word,List.length_cons] at len
      omega
    by_cases tail : Covers r ys
    · by_cases eq : a.1 = b
      · subst b; exact center h (by omega) hv no tail room hb fix
      · apply ih (h.slide tail room) (by simp; omega) (Nat.le_trans (by simp) hv)
        rw [visits_cons]
        exact fun moved => fix (moved.resolve_left eq)
    · exact lastLow h hu hv b hb fix tail

theorem high_empty (h : n ≤ r) (c : Board n p) (xs : List (Move n p)) :
    high r c xs = [] := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp only [high,ite_eq_left (show a.1.val < r by omega),ih]

/-- Start with the whole path read backwards. The prescribed suffix
of that reading survives, with its actual disk labels and join board,
even if the central move is duplicated. -/
theorem fork_reserved (hp : 2 ≤ p) {U V : Word p} {P : Fin p}
    {c : Board n p} {ys : List (Move n p)}
    (ly : LegalPath c ys) (all : ∀ i, Visits ys i) (words : word c ys = (U++V).reverse)
    (away : Avoids P U) (mark : L.Marks c ys) (room : L.moves.length ≤ U.length) :
    ∃ f : Fork n (U ++ V), f.ys.length ≤ V.length ∧ L.Marks f.u f.xs := by
  let R : EndBlock n p := ⟨c,[]⟩
  have seed : Possible n L R (U ++ V) (U ++ V).length V.length 0 := by
    refine ⟨_,ys,[],⟨ly,trivial,fun _ hi => by omega,fun _ hi => by omega,
      fun i => .inl (all i),?_,mark,⟨[],rfl,rfl⟩⟩,?_,Nat.zero_le _⟩
    · simp [words,word]
    · have len := congrArg List.length words
      rw [List.length_reverse,length_word] at len
      exact Nat.le_of_eq len
  obtain ⟨r,hr,⟨d,xs,zs,h,hu,hv⟩,maxr⟩ := maximal (Nat.zero_le n) seed
  by_cases lt : r < n
  · have no := maxr lt
    let b : Fin n := ⟨r,lt⟩
    by_cases moved : Visits xs b
    · have no' : ¬Possible n R L (U ++ V).reverse V.length (U ++ V).length (r+1) := by
        rintro ⟨e,as,bs,h',ha,hb⟩
        exact no ⟨e,bs,as,by simpa using h'.swap,hb,ha⟩
      have bound : ∀ A B : Word p, A ++ B = (U ++ V).reverse →
          A.length = V.length → ∃ Q, Avoids Q B := by
        intro A B he len
        rw [List.reverse_append] at he
        have equal : B = U.reverse := List.append_inj_right he (by simpa using len)
        exact ⟨P,fun e mem => away e (List.mem_reverse.mp (equal ▸ mem))⟩
      obtain ⟨f,small,_,_,kept⟩ := seek h.swap no'
        (by rw [List.length_reverse,List.length_append]; omega) bound hv hu b rfl
        (not_both h hu hv no b rfl moved)
      have result : ∃ g : Fork n (U ++ V).reverse.reverse,
          g.ys.length ≤ V.length ∧ L.Marks g.u g.xs := ⟨f.flip,small,kept⟩
      rw [List.reverse_reverse] at result
      exact result
    · have bound : ∀ A B : Word p, A ++ B = U ++ V →
          A.length = (U ++ V).length → ∃ Q, Avoids Q B := by
        intro A B he len
        rw [← he,List.length_append] at len
        have empty := List.eq_nil_of_length_eq_zero (show B.length = 0 by omega)
        exact ⟨P,by simp [empty,Avoids]⟩
      obtain ⟨f,_,small,kept,_⟩ := seek h no (by simp [R]) bound hu hv b rfl moved
      exact ⟨f,small,kept⟩
  · have ne : (⟨0,by omega⟩ : Fin p) ≠ ⟨1,by omega⟩ := by simp
    obtain ⟨f,_,small,kept,_⟩ := h.finish hu hv hr ne
      (by simp [high_empty (show n ≤ r by omega),Avoids])
      (by simp [high_empty (show n ≤ r by omega),Avoids])
    exact ⟨f,small,kept⟩

/-- If an initial segment avoids a peg, the cut can be taken so that
even the repeated central letter on the right belongs to the suffix. -/
theorem fork_after (hp : 2 ≤ p) {U V : Word p} {P : Fin p}
    (play : Plays n (U ++ V)) (away : Avoids P U) :
    ∃ f : Fork n (U ++ V), f.ys.length ≤ V.length := by
  obtain ⟨c,ms,leg,all,eq⟩ := play
  obtain ⟨ys,ly,_,words,seen⟩ := backwards c ms leg
  have mark : (EndBlock.mk (run (run c ms) ys) []).Marks (run c ms) ys :=
    ⟨ys,by simp,rfl⟩
  obtain ⟨f,small,_⟩ := fork_reserved hp ly (fun i => (seen i).mpr (all i))
    (by rw [words,eq]) away mark (Nat.zero_le _)
  exact ⟨f,small⟩

theorem fork (hp : 2 ≤ p) (c : Board n p) (ms : List (Move n p))
    (leg : LegalPath c ms) (all : ∀ i, Visits ms i) : Nonempty (Fork n (word c ms)) := by
  obtain ⟨f,_⟩ := fork_after (n := n) (P := ⟨0,by omega⟩)
    (U := []) (V := word c ms) hp ⟨c,ms,leg,all,rfl⟩ (by simp [Avoids])
  exact ⟨f⟩

end Hanoi.Replay

end ModHanoiReplayCut

section ModHanoiReplaySupport

/-! Passing from prices of two projected arms to a supporting line at
twice the slope. Induction on the slope leaves the replay sizes unrestricted. -/
namespace Hanoi.Replay
open Essential GrosuCut

variable {p n μ K D : Nat} {w : Word p}

/-- A supporting line for the minimum length of an essential path. -/
def Support (p μ K : Nat) : Prop :=
  ∀ {n} (c : Board n p) (xs : List (Move n p)), LegalPath c xs →
    (∀ i, Visits xs i) → μ*n ≤ xs.length + K

def PairPrice (p μ D : Nat) : Prop :=
  ∀ {m} (c : Board m p) (xs ys : List (Move m p)) (P Q : Fin p), P ≠ Q →
    LegalPath c xs → LegalPath c ys → Avoids P (word c xs) → Avoids Q (word c ys) →
    (∀ i, Visits xs i ∨ Visits ys i) →
    ∃ i j, ∃ X Y : Word p, Plays i X ∧ X.Sublist (word c xs) ∧
      Plays j Y ∧ Y.Sublist (word c ys) ∧
      2*μ*m + X.length + Y.length ≤ xs.length + ys.length + μ*(i+j) + D

theorem Support.play (s : Support p μ K) (h : Plays n w) : μ*n ≤ w.length + K := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  rw [length_word]
  exact s c xs hx all

private theorem liftPair {r : Nat} (hr : r ≤ n) (u v : Board n p)
    (xs ys : List (Move n p)) (P Q : Fin p) (diff : P ≠ Q)
    (left : LegalPath u xs) (right : LegalPath v ys)
    (loL : Covers r xs) (loR : Covers r ys)
    (seen : ∀ i, Visits xs i ∨ Visits ys i)
    (common : ∀ i : Fin n, r ≤ i.val → u i = v i)
    (offL : Avoids P (high r u xs)) (offR : Avoids Q (high r v ys))
    (q : PairPrice p μ D) :
    ∃ i j, ∃ X Y : Word p, Plays i X ∧ X.Sublist (word u xs) ∧
      Plays j Y ∧ Y.Sublist (word v ys) ∧
      2*μ*n + X.length + Y.length ≤ xs.length + ys.length + μ*(i+j) + D := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  obtain ⟨as,la,ea,va⟩ := projectUpper r u xs left
  obtain ⟨bs,lb,eb,vb⟩ := projectUpper r v ys right
  have eq : upper (r := r) u = upper (r := r) v :=
    funext (fun i => common (Fin.natAdd r i) (Nat.le_add_right ..))
  rw [← eq] at lb eb
  obtain ⟨i,j,A,B,pa,sa,pb,sb,cost⟩ := q (upper u) as bs P Q diff la lb
    (by rwa [ea]) (by rwa [eb]) (fun i => (seen (Fin.natAdd r i)).imp (va i) (vb i))
  rw [ea] at sa
  rw [eb] at sb
  obtain ⟨X,px,sx,lx⟩ := reinsert r u xs left loL sa pa
  obtain ⟨Y,py,sy,ly⟩ := reinsert r v ys right loR sb pb
  rw [← ea,length_word] at lx
  rw [← eb,length_word] at ly
  refine ⟨_,_,X,Y,px,sx,py,sy,?_⟩
  simp only [Nat.mul_add,Nat.mul_assoc] at cost ⊢
  omega

/-- Replays on both sides of a fork, each still in its own arm. -/
theorem Fork.price (f : Fork n w) (q : PairPrice p μ D) :
    ∃ i j, ∃ X Y : Word p, Plays i X ∧ X.Sublist (word f.u f.xs) ∧
      Plays j Y ∧ Y.Sublist (word f.v f.ys) ∧
      2*μ*n + X.length + Y.length ≤ w.length + 1 + μ*(i+j) + D := by
  obtain ⟨i,j,X,Y,x,s,y,t,h⟩ := liftPair f.bound f.u f.v f.xs f.ys f.P f.Q f.diff
    f.left f.right f.loL f.loR f.seen f.common f.offL f.offR q
  exact ⟨i,j,X,Y,x,s,y,t,by have := f.len; omega⟩

theorem Support.double (s : Support p μ K) (hp : 2 ≤ p) (q : PairPrice p μ D) :
    Support p (2*μ) (2*K + D + 1) := by
  intro n c xs leg all
  obtain ⟨f⟩ := fork hp c xs leg all
  obtain ⟨i,j,X,Y,x,_,y,_,h⟩ := f.price q
  have a := s.play x
  have b := s.play y
  rw [length_word,Nat.mul_add] at h
  omega

/-- Keep the right-hand replay. This version can be used even if part
of the initial segment is unavailable for replay. -/
theorem Fork.rightPrice (f : Fork n w) (s : Support p μ K) (q : PairPrice p μ D) :
    ∃ j, ∃ Y : Word p, Plays j Y ∧ Y.Sublist (word f.v f.ys) ∧
      2*μ*n + Y.length ≤ w.length + μ*j + (K + D + 1) := by
  obtain ⟨i,j,X,Y,x,_,y,sub,h⟩ := f.price q
  have a := s.play x
  rw [Nat.mul_add] at h
  exact ⟨j,Y,y,sub,by omega⟩

theorem Support.free (s : Support p μ K) (hp : 2 ≤ p) (q : PairPrice p μ D)
    (h : Plays n w) : ∃ j, ∃ Y : Word p, Plays j Y ∧ Y.Sublist w ∧
      2*μ*n + Y.length ≤ w.length + μ*j + (K + D + 1) := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  obtain ⟨f⟩ := fork hp c xs hx all
  obtain ⟨j,Y,y,sub,cost⟩ := f.rightPrice s q
  exact ⟨j,Y,y,sub.trans f.suf.sublist,cost⟩

end Hanoi.Replay

end ModHanoiReplaySupport

section ModHanoiReplayGates

/-! Exact rank splitting with a word of simultaneous peg clearances.
An event is either a move or a set of pegs observed empty. The emitted
word remembers the old observations and the two endpoints of each move. -/
namespace Hanoi.Replay.Gates
open Essential

abbrev Mask (p : Nat) := Fin p → Prop
abbrev Request (p : Nat) := List (Mask p)
variable {n m p : Nat}

def ends (x y : Fin p) : Mask p := fun z => z = x ∨ z = y

inductive Reads : Board n p → List (Move n p) → Request p → Request p → Prop
  | done (c) : Reads c [] [] []
  | move {c xs W U i b} (leg : Legal c (i,b)) (rest : Reads (place c i b) xs W U) :
      Reads c ((i,b)::xs) W (ends (c i) b :: U)
  | see {c xs W U} {A : Mask p} (free : ∀ i, ¬ A (c i)) (rest : Reads c xs W U) :
      Reads c xs (A::W) (A::U)

variable {c : Board n p} {d : Board m p} {xs : List (Move n p)}
    {ys : List (Move m p)} {U V W : Request p}

theorem Reads.legal (h : Reads c xs W U) : LegalPath c xs := by
  induction h with
  | done => trivial
  | move leg _ ih => exact ⟨leg,ih⟩
  | see _ _ ih => exact ih

theorem Reads.length (h : Reads c xs W U) : U.length = W.length + xs.length := by
  induction h <;> simp only [List.length_nil, List.length_cons] <;> omega

theorem no_requests (c : Board n p) (xs : List (Move n p)) :
    (∃ U, Reads c xs [] U) ↔ LegalPath c xs := by
  constructor
  · rintro ⟨_,h⟩
    exact h.legal
  · intro h
    induction xs generalizing c with
    | nil => exact ⟨_,.done c⟩
    | cons a xs ih =>
      obtain ⟨i,b⟩ := a
      obtain ⟨_,tail⟩ := ih _ h.2
      exact ⟨_,.move h.1 tail⟩

def Joined (xs : List (Move n p)) (ys : List (Move m p))
    (zs : List (Move (n+m) p)) : Prop :=
  zs.length = xs.length + ys.length ∧
  (∀ i : Fin n, Visits zs (i.castAdd m) ↔ Visits xs i) ∧
  (∀ i : Fin m, Visits zs (Fin.natAdd n i) ↔ Visits ys i)

variable {zs : List (Move (n+m) p)}

theorem Joined.left (j : Joined xs ys zs) (i : Fin n) (b : Fin p) :
    Joined ((i,b)::xs) ys ((i.castAdd m,b)::zs) := by
  obtain ⟨len,l,r⟩ := j
  refine ⟨by simp [len,Nat.succ_add],?_,?_⟩
  · intro t
    rw [visits_cons,visits_cons,l]
    simp [Fin.ext_iff]
  · intro t
    rw [visits_cons,r]
    simp [Fin.ext_iff]; omega

theorem Joined.right (j : Joined xs ys zs) (i : Fin m) (b : Fin p) :
    Joined xs ((i,b)::ys) ((Fin.natAdd n i,b)::zs) := by
  obtain ⟨len,l,r⟩ := j
  refine ⟨by simp [len,Nat.add_assoc],?_,?_⟩
  · intro t
    rw [visits_cons,l]
    simp [Fin.ext_iff]; omega
  · intro t
    rw [visits_cons,visits_cons,r]
    simp [Fin.ext_iff]

/-- Lower disks read exactly the word emitted by the larger disks. -/
theorem merge (lo : Reads c xs U V) (hi : Reads d ys W U) :
    ∃ zs, Reads (stack c d) zs W V ∧ Joined xs ys zs ∧
      run (stack c d) zs = stack (run c xs) (run d ys) := by
  induction lo generalizing d ys W with
  | done c =>
    cases hi
    exact ⟨[],.done _,⟨rfl,by simp [Visits],by simp [Visits]⟩,rfl⟩
  | @move c xs W U i b leg _ ih =>
    obtain ⟨z,zok,j,final⟩ := ih hi
    refine ⟨(i.castAdd m,b)::z,?_,j.left i b,?_⟩
    · rw [← stack_left c d i]
      exact .move ((legal_left ..).mpr leg) (by rw [place_left]; exact zok)
    · simpa only [run,place_left] using final
  | @see c xs W U A free _ ih =>
    cases hi with
    | @move d ys R _ i b leg tail =>
      obtain ⟨z,zok,j,final⟩ := ih tail
      refine ⟨(Fin.natAdd n i,b)::z,?_,j.right i b,?_⟩
      · rw [← stack_right c d i]
        apply Reads.move
        · exact (legal_right ..).mpr ⟨leg,fun a => by simpa [ends] using free a⟩
        · rw [place_right]
          exact zok
      · simpa only [run,place_right] using final
    | see clear tail =>
      obtain ⟨z,zok,j,final⟩ := ih tail
      refine ⟨z,.see ?_ zok,j,final⟩
      intro i
      induction i using Fin.addCases with
      | left i => simpa using free i
      | right i => simpa using clear i

/-- The converse retains both observed words and both endpoint boards. -/
theorem splitAt (h : Reads (stack c d) zs W V) :
    ∃ xs ys U, Reads c xs U V ∧ Reads d ys W U ∧ Joined xs ys zs ∧
      run (stack c d) zs = stack (run c xs) (run d ys) := by
  induction V generalizing c d zs W with
  | nil =>
    cases h
    exact ⟨[],[],[],.done _,.done _,⟨rfl,by simp [Visits],by simp [Visits]⟩,rfl⟩
  | cons A V ih =>
    cases h with
    | @move _ z R _ i b leg tail =>
      induction i using Fin.addCases with
      | left i =>
        rw [place_left] at tail
        obtain ⟨x,y,T,hx,hy,j,final⟩ := ih tail
        refine ⟨(i,b)::x,y,T,?_,hy,j.left i b,?_⟩
        · rw [stack_left]
          exact .move ((legal_left ..).mp leg) hx
        · simpa only [run,place_left] using final
      | right i =>
        rw [place_right] at tail
        obtain ⟨x,y,T,hx,hy,j,final⟩ := ih tail
        obtain ⟨legal,clear⟩ := (legal_right ..).mp leg
        refine ⟨x,(i,b)::y,ends (d i) b::T,?_,.move legal hy,j.right i b,?_⟩
        · rw [stack_right]
          exact .see (fun a => by simpa [ends] using clear a) hx
        · simpa only [run,place_right] using final
    | see free tail =>
      obtain ⟨x,y,T,hx,hy,j,final⟩ := ih tail
      exact ⟨x,y,A::T,.see (fun i => by simpa using free (i.castAdd m)) hx,
        .see (fun i => by simpa using free (Fin.natAdd n i)) hy,j,final⟩

def Emits (r : Nat) (W U : Request p) (cost : Nat) : Prop :=
  ∃ (c : Board r p) (xs : List (Move r p)), Reads c xs W U ∧ (∀ i, Visits xs i) ∧ xs.length = cost

def Feasible (r : Nat) (W : Request p) (cost : Nat) : Prop :=
  ∃ U, Emits r W U cost

/-- Exact convolution, also when either component is empty. -/
theorem convolution (n m : Nat) (W : Request p) (t : Nat) :
    Feasible (n+m) W t ↔
    ∃ U a b, Feasible n U a ∧ Emits m W U b ∧ a+b=t := by
  constructor
  · rintro ⟨V,c,z,h,all,rfl⟩
    rw [← stack_lower_upper (r:=n) (m:=m) c] at h
    obtain ⟨x,y,U,hx,hy,⟨len,l,r⟩,_⟩ := splitAt h
    exact ⟨U,x.length,y.length,⟨V,_,x,hx,fun i => (l i).mp (all _),rfl⟩,
      ⟨_,y,hy,fun i => (r i).mp (all _),rfl⟩,len.symm⟩
  · rintro ⟨U,a,b,⟨V,c,x,hx,vx,rfl⟩,⟨d,y,hy,vy,rfl⟩,rfl⟩
    obtain ⟨z,hz,⟨len,l,r⟩,_⟩ := merge hx hy
    refine ⟨V,_,z,hz,?_,len⟩
    intro i
    induction i using Fin.addCases with
    | left i => exact (l i).mpr (vx i)
    | right i => exact (r i).mpr (vy i)

/-- A bound on the savings after a fixed observation word. -/
def Bound (μ : Nat) (W : Request p) (k : Nat) : Prop :=
  ∀ n a, Feasible n W a → μ*n ≤ a+k

/-- A single transition inserts just one larger disk. -/
def Price (μ : Nat) (P : Request p → Nat) : Prop :=
  ∀ W U b, Emits 1 W U b → μ + P U ≤ b + P W

theorem Price.bound {μ : Nat} {P : Request p → Nat} (h : Price μ P) (W : Request p) :
    Bound μ W (P W) := by
  intro r t f
  induction r generalizing W t with
  | zero => simp
  | succ n ih =>
    obtain ⟨U,a,b,lo,hi,rfl⟩ := (convolution n 1 W t).mp f
    have small := ih U a lo
    have big := h W U b hi
    rw [Nat.mul_succ]
    omega

theorem empty_feasible (W : Request p) : Feasible 0 W 0 := by
  let c : Board 0 p := fun i => Fin.elim0 i
  have h : Reads c [] W W := by
    induction W with
    | nil => exact .done _
    | cons A W ih => exact .see (fun i => Fin.elim0 i) ih
  exact ⟨_,c,[],h,fun i => Fin.elim0 i,rfl⟩

/-- Every global line admits a pointwise least certificate. -/
theorem least_price {μ K : Nat} (s : Support p μ K) :
    ∃ P : Request p → Nat, Price μ P ∧ P [] ≤ K ∧
      ∀ W k, Bound μ W k → P W ≤ k := by
  have exists_min (W : Request p) : ∃ k, Bound μ W k ∧ ∀ r, Bound μ W r → k ≤ r := by
    apply Hanoi.least_witness
    refine ⟨K,?_⟩
    rintro r a ⟨_,c,x,h,v,rfl⟩
    exact s c x h.legal v
  let P := fun W => Classical.choose (exists_min W)
  have spec (W : Request p) : Bound μ W (P W) ∧ ∀ k, Bound μ W k → P W ≤ k :=
    Classical.choose_spec (exists_min W)
  refine ⟨P,?_,(spec []).2 K ?_,fun W => (spec W).2⟩
  · intro W U b hi
    have add (n a : Nat) (lo : Feasible n U a) : μ*(n+1) ≤ a+b+P W :=
      (spec W).1 _ _ ((convolution n 1 W (a+b)).mpr ⟨U,a,b,lo,hi,rfl⟩)
    have nonneg := add 0 0 (empty_feasible U)
    simp only [Nat.zero_add,Nat.mul_one] at nonneg
    have cap : Bound μ U (b+P W-μ) := by
      intro n a lo
      have h := add n a lo
      rw [Nat.mul_succ] at h
      omega
    have := (spec U).2 _ cap
    omega
  · rintro r a ⟨_,c,x,h,v,rfl⟩
    exact s c x h.legal v

theorem support_iff (p μ K : Nat) :
    Support p μ K ↔ ∃ P : Request p → Nat, Price μ P ∧ P [] ≤ K := by
  constructor
  · intro s
    obtain ⟨P,h,k,_⟩ := least_price s
    exact ⟨P,h,k⟩
  · rintro ⟨P,h,k⟩ n c x leg all
    obtain ⟨U,read⟩ := (no_requests c x).mpr leg
    exact Nat.le_trans (h.bound [] n _ ⟨U,c,x,read,all,rfl⟩) (Nat.add_le_add_left k _)

namespace Example

/-- A four-peg word, embedded on any four distinct pegs. -/
def before (a b c d : Fin p) : Request p :=
  [ends a b, ends b c, ends c d, ends a d, ends a c, ends b c,
   ends b d, ends c d, ends b c, ends a b, ends a d]

def after (a b c d : Fin p) : Request p :=
  [ends a b, ends b c, ends d b, ends c d, ends a d, ends a c,
   ends b a, ends b c, ends b d, ends c d, ends b c, ends a c, ends a b, ends a d]

theorem insert_three (a b c d : Fin p) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Emits 1 (before a b c d) (after a b c d) 3 := by
  have single (i : Fin 1) : i = 0 := by omega
  refine ⟨fun _ => d, [(0,b),(0,a),(0,c)],?_,?_,rfl⟩
  · unfold before after
    repeat' first | apply Reads.see | apply Reads.move | apply Reads.done
    all_goals simp [Legal,ends,place,single,ab,ac,ad,bc,bd,cd,
      Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
  · intro i
    exact ⟨(0,b),by simp,(single i).symm⟩

theorem price_gap (a b c d : Fin p) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) {P : Request p → Nat} (h : Price 4 P) :
    P (after a b c d) + 1 ≤ P (before a b c d) := by
  have := h _ _ _ (insert_three a b c d ab ac ad bc bd cd)
  omega

end Example

end Hanoi.Replay.Gates

end ModHanoiReplayGates

section ModHanoiReplayFive

/-! Five-peg consequences of the two-arm inequality. All implications here
are conditional on QFive, including the exact tower-transfer theorem. -/
namespace Hanoi.Replay
open Essential IntervalBound FrameLevels Propagation

/-- The replay price Q at each level l = t+4. No restriction on the
numbers of replay disks is necessary for this formulation. -/
def QFive : Prop :=
  ∀ t : Nat, PairPrice 5 (2^(t+1)) (2^(t+2)*(tri (t+3)+1) + 1)

def deficit : Nat → Nat
  | 0 => 10
  | t+1 => 2*deficit t + (2^(t+2)*(tri (t+3)+1) + 1) + 1

theorem QFive.support (q : QFive) (t : Nat) : Support 5 (2^(t+1)) (deficit t) := by
  induction t with
  | zero =>
    intro n c xs leg all
    have h := Grosu.twice_minus_pairs n 4 c xs leg all
    change 2*n - 10 ≤ xs.length at h
    change 2*n ≤ xs.length + 10
    omega
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm,deficit]
    exact ih.double (by decide) (q t)

private theorem twice (l n : Nat) : 2^(l+1)*n = 2*(2^l*n) := by
  rw [Nat.pow_succ]; ac_rfl

/-- The duplicated central letter exactly accounts for the last unit in
the recurrence of the supporting-line deficit. -/
theorem deficit_exact (t : Nat) :
    4*deficit t + costFive (t+3) + 9 = 2^(t+3)*tet (t+3) := by
  induction t with
  | zero => decide
  | succ t ih =>
    change 4*deficit (t+1) + costFive (t+3+1) + 9 = 2^(t+3+1)*tet (t+3+1)
    rw [deficit,costFive,costFour_succ,tet,tri_succ (t+3),
      Nat.mul_comm (t+3) (2^(t+3+1))]
    simp only [Nat.mul_add,twice,Nat.mul_one] at ih ⊢
    have pow : 2^(t+3) = 2^(t+2)*2 := Nat.pow_succ 2 (t+2)
    omega

theorem QFive.essential_cell (q : QFive) (t e : Nat) :
    EssentialLowerBound (tet (t+3)+e) 5 ((costFive (t+3) + 2^(t+3)*e + 12)/4) := by
  intro c xs leg all
  have h := q.support t c xs leg all
  have eq := deficit_exact t
  rw [Nat.mul_add] at h
  rw [twice,twice] at eq
  rw [twice,twice]
  omega

theorem startFour (l : Nat) : start 1 l = tri l := by
  induction l with
  | zero => rw [start]; rfl
  | succ l ih => rw [start,start,ih,tri_succ,Nat.add_assoc]

theorem startFive (l : Nat) : start 2 l = tet l := by
  induction l with
  | zero => rw [start]; rfl
  | succ l ih => rw [start,ih,startFour,tet]

theorem widthFive (l : Nat) : width 2 l = tri (l+1) := by
  have h := next_start 2 l
  rw [startFive,startFive,tet] at h
  exact (Nat.add_left_cancel h).symm

theorem baseFour (l : Nat) : base 1 l = costFour l := by
  induction l with
  | zero => rw [base]; rfl
  | succ l ih => rw [base,base,ih,costFour]

theorem baseFive (l : Nat) : base 2 l = costFive l := by
  induction l with
  | zero => rw [base]; rfl
  | succ l ih => rw [base,ih,baseFour,costFive]

theorem costFive_eq (l e : Nat) (room : e ≤ width 2 l) :
    cost 2 l e = frameFive (start 2 l+e) := by
  rw [widthFive] at room
  rw [cost,baseFive,startFive,five_level l e room]

private theorem cell (n : Nat) : ∃ l e, n = tet l+e ∧ e < tri (l+1) := by
  induction n with
  | zero => exact ⟨0,0,rfl,by decide⟩
  | succ n ih =>
    obtain ⟨l,e,eq,room⟩ := ih
    by_cases full : e+1 = tri (l+1)
    · refine ⟨l+1,0,?_,?_⟩
      · rw [tet]; omega
      · rw [tri_succ]; omega
    · exact ⟨l,e+1,by omega,by omega⟩

theorem QFive.lower (q : QFive) (l e : Nat) :
    EssentialLowerBound (start 2 (l+2)+e) 5 ((cost 2 (l+2) e + 12)/4) := by
  rw [startFive,cost,baseFive]
  cases l with
  | zero =>
    change EssentialLowerBound (4+e) 5 ((7+4*e+12)/4)
    rw [show (7+4*e+12)/4 = 4+e by omega]
    exact Grosu.disk_count _ _
  | succ t => exact q.essential_cell t e

/-- Exact essential cost from four disks on. The matching upper bound
even changes the peg of every disk and permits any initial hole. -/
theorem QFive.grosu (q : QFive) (n : Nat) (hn : 4 ≤ n) :
    EssentialLowerBound n 5 ((frameFive n + 9)/4) ∧
    ChangingPath n 5 ((frameFive n + 9)/4) ∧ (frameFive n + 9) % 4 = 0 := by
  obtain ⟨l,e,eq,room⟩ := cell n
  have hi : 2 ≤ l := by
    by_cases le : l ≤ 1
    · have a := tet_mono le
      have b := tri_mono (show l+1 ≤ 2 by omega)
      change tet l ≤ 1 at a
      change tri (l+1) ≤ 3 at b
      omega
    · omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 2 t] at eq room
  rw [← startFive] at eq
  subst n
  rw [← widthFive] at room
  have room := Nat.le_of_lt room
  rw [← costFive_eq _ _ room]
  have lower := q.lower t e
  obtain ⟨f,upper,bound⟩ := essential_frame_upper 2 t e room
  have pay := upper.lower_le (⟨0,by decide⟩ : Fin 5) lower
  have eq : (cost 2 (t+2) e + 9)/4 = f := by omega
  have ceil : (cost 2 (t+2) e + 9)/4 = (cost 2 (t+2) e + 12)/4 := by omega
  exact ⟨ceil.symm ▸ lower,eq.symm ▸ upper,by omega⟩

/-- For every number of disks, the minimum legal tower-transfer length
on five pegs equals the Frame–Stewart split-plan cost, assuming QFive. -/
theorem QFive.distance_eq (q : QFive) (n : Nat) :
    distance 2 n = frameFive n := by
  by_cases small : n ≤ tri 4
  · obtain ⟨l,e,h,room,dist⟩ := optimal_through_pairs 2 n small
    exact dist.trans ((costFive_eq _ _ room).trans (congrArg frameFive h.symm))
  obtain ⟨l,e,h,room⟩ := cell n
  cases l with
  | zero =>
    change n = 0+e at h
    change e < 1 at room
    change ¬n ≤ 10 at small
    omega
  | succ t =>
    rw [← startFive] at h
    subst n
    rw [← widthFive] at room
    have room := Nat.le_of_lt room
    rw [← costFive_eq _ _ room]
    exact tower_of_sharp_essential 2 t e _ room (q.lower t e) (by omega)

theorem QFive.frame_stewart (q : QFive) (n : Nat) :
    TowerLowerBound n 5 (frameFive n) ∧
    ∀ a b : Fin 5, Reach (n := n) (fun _ => a) (fun _ => b) (frameFive n) :=
  ⟨by rw [← q.distance_eq]; exact tower_lower 2 n, frameFive_transfer n⟩

end Hanoi.Replay

end ModHanoiReplayFive
