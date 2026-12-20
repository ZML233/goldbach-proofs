import Conjectures.ArxivProblems.FrameStewart.SmallPegs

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

section ModHanoiGrosuCut

/-! Cuts in paths with arbitrary initial and final boards. -/
namespace Hanoi.GrosuCut
open Essential

variable {n p : Nat}

/-- The lowest b disks have all moved. The disk of index b is excluded. -/
def Covers (b : Nat) (ms : List (Move n p)) : Prop :=
  ∀ i : Fin n, i.val < b → Visits ms i

def Twice (b : Nat) (ms : List (Move n p)) : Prop :=
  ∃ xs ys, ms = xs ++ ys ∧ Covers b xs ∧ Covers b ys

private theorem completion {b : Nat} (xs ys : List (Move n p))
    (missing : ¬ Covers b xs) (full : Covers b (xs ++ ys)) :
    ∃ us m vs, xs ++ ys = us ++ m :: vs ∧ m.1.val < b ∧
      ¬ Visits us m.1 ∧ Covers b (us ++ [m]) := by
  induction ys generalizing xs with
  | nil => exact False.elim (missing (by simpa using full))
  | cons a ys ih =>
    by_cases done : Covers b (xs ++ [a])
    · have need : a.1.val < b ∧ ¬ Visits xs a.1 := by
        apply Classical.byContradiction
        intro no
        apply missing
        intro i hi
        obtain ⟨m,hm,eq⟩ := done i hi
        rcases List.mem_append.mp hm with old | new
        · exact ⟨m,old,eq⟩
        · have e := List.mem_singleton.mp new
          subst m
          subst i
          exact Classical.byContradiction (fun h => no ⟨hi,h⟩)
      exact ⟨xs,a,ys,rfl,need.1,need.2,done⟩
    · simpa using ih (xs ++ [a]) done (by simpa using full)

/-- Removing the move that first completes a set leaves one peg blocked
on each side. The two pegs differ even if the two blockers differ. -/
theorem two_blockers (c : Board n p) (ms : List (Move n p)) (b : Fin n)
    (leg : LegalPath c ms) (all : ∀ i, Visits ms i) (no : ¬ Twice (b.val+1) ms) :
    ∃ xs m ys d, ms = xs ++ m :: ys ∧ m.1 ≤ b ∧ d ≤ b ∧ ¬ Visits xs m.1 ∧
      ¬ Visits ys d ∧ c m.1 ≠ run c (xs ++ [m]) d ∧ Covers (b.val+1) (xs ++ [m]) := by
  have start : ¬ Covers (b.val+1) ([] : List (Move n p)) := by
    intro h
    simpa [Visits] using h b (by omega)
  obtain ⟨xs,m,ys,eq,low,station,done⟩ := completion [] ms start (fun i _ => all i)
  rw [List.nil_append] at eq
  subst ms
  have bad : ¬ Covers (b.val+1) ys := fun h => no ⟨xs ++ [m],ys,by simp,done,h⟩
  unfold Covers at bad
  obtain ⟨d,hh⟩ := Classical.not_forall.mp bad
  have hd : d ≤ b := by
    by_cases h : d.val < b.val+1
    · omega
    · exact False.elim (hh (fun l => False.elim (h l)))
  refine ⟨xs,m,ys,d,rfl,by omega,hd,station,fun v => hh (fun _ => v),?_,done⟩
  have fixed : ∀ a ∈ xs, a.1 ≠ m.1 := fun a ha e => station ⟨a,ha,e⟩
  have ⟨lx,lr⟩ := (legalPath_append ..).mp leg
  have keep := run_stationary c m.1 xs fixed
  rw [run_append]
  change c m.1 ≠ place (run c xs) m.1 m.2 d
  by_cases same : d = m.1
  · simpa [place,same,keep] using lr.1.1
  rw [show place (run c xs) m.1 m.2 d = run c xs d by simp [place,same]]
  by_cases lt : d < m.1
  · exact fun e => (lr.1.2 d lt).1 (e.symm.trans keep.symm)
  obtain ⟨a,ha,ea⟩ := done d (by omega)
  have visit : Visits xs d := by
    rcases List.mem_append.mp ha with h | h
    · exact ⟨a,h,ea⟩
    · exact False.elim (same ((List.mem_singleton.mp h) ▸ ea.symm))
  have off := barrier m.1 d (by omega) c xs lx station
  exact ((off.2 (fun e => off.1 e visit)).finish).symm

/-- The cost of a projected essential path is paid by the selected disks. -/
private theorem sum_counts (ds : List (Fin n)) (ms : List (Move n p)) (nd : ds.Nodup) :
    (ds.map (fun d => movesOf [d] ms)).sum = movesOf ds ms := by
  induction ds with
  | nil => simp [movesOf]
  | cons d ds ih =>
    rw [movesOf_cons ms d ds nd, List.map_cons, List.sum_cons, ih (List.nodup_cons.mp nd).2]

private theorem fixed_price (s : Fin n) (ds : List (Fin n))
    (sorted : ds.Pairwise (· < ·)) (larger : ∀ d ∈ ds, s < d)
    (c : Board n (p+2)) (ms : List (Move n (p+2))) (legal : LegalPath c ms)
    (fixed : ¬ Visits ms s) (vis : ∀ d ∈ ds, Visits ms d)
    {G : Nat} (bound : EssentialLowerBound ds.length (p+1) G) :
    G ≤ movesOf ds ms := by
  have off (i : Fin ds.length) := barrier s (ds.get i) (larger _ (List.get_mem _ i)) c ms legal fixed
  have safe := throughout_all (fun i => (off i).2 (fun eq => (off i).1 eq (vis _ (List.get_mem _ i))))
  obtain ⟨ys,hy,_,_,counts⟩ := replay_counts ds.get (order_get ds sorted) (· ≠ c s)
    (omitPeg (c s)) (fun _ _ => omit_inj) c ms legal safe
  have hit (i : Fin ds.length) : Visits ys i := by
    obtain ⟨m,hm,eq⟩ := vis _ (List.get_mem ds i)
    have pos : 0 < movesOf [ds.get i] ms := List.countP_pos_iff.mpr ⟨m,hm,by simp [eq]⟩
    rw [← counts] at pos
    obtain ⟨a,ha,e⟩ := List.countP_pos_iff.mp pos
    exact ⟨a,ha,by simpa using e⟩
  have rng (i : Fin ds.length) : i ∈ List.finRange ds.length :=
    List.mem_iff_get.mpr ⟨⟨i.val,by simp⟩,by simp⟩
  have map : (List.finRange ds.length).map ds.get = ds := by
    apply List.ext_getElem
    · simp
    · intro i h h'; simp
  have nd : (List.finRange ds.length).Nodup := by
    have ord : (List.finRange ds.length).Pairwise (· < ·) := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt; simpa [Fin.lt_def] using lt
    exact ord.imp (fun h => Fin.ne_of_lt h)
  have eq := sum_counts _ ys nd
  simp only [counts] at eq
  have len : movesOf (List.finRange ds.length) ys = ys.length := by simp [movesOf,rng]
  rw [← sum_counts _ ms (sorted.imp (fun h => Fin.ne_of_lt h))]
  have remap := congrArg (fun l : List (Fin n) => (l.map (fun i => movesOf [i] ms)).sum) map
  simp only [List.map_map, Function.comp_def] at remap
  exact Nat.le_trans (bound _ ys hy hit) (Nat.le_of_eq (len.symm.trans (eq.symm.trans remap)))

private theorem side_price (b : Fin n) (ds : List (Fin n)) (above : ∀ i ∈ ds, b < i)
    (ms : List (Move n p)) :
    movesOf ds ms + (belowMoves b ms).length + movesOf [b] ms ≤ ms.length := by
  induction ms with
  | nil => simp [movesOf,belowMoves]
  | cons m ms ih =>
    by_cases h : m.1 ∈ ds
    · have := above _ h
      simp [movesOf,belowMoves,h,show ¬ m.1.val < b.val by omega,
        show m.1 ≠ b by omega] at ih ⊢
      omega
    · by_cases e : m.1=b
      · simp [movesOf,belowMoves,e,show b ∉ ds from e ▸ h] at ih ⊢
        omega
      · simp [movesOf,belowMoves,h,e] at ih ⊢
        split <;> try simp only [List.length_cons]
        all_goals omega

private theorem below_length (b : Fin n) (l r : List (Move n p)) : (belowMoves b (l++r)).length =
    (belowMoves b l).length + (belowMoves b r).length := by
  induction l with
  | nil => simp [belowMoves]
  | cons m l ih => simp only [List.cons_append,belowMoves]; split <;> simp [ih,Nat.add_right_comm]

private theorem twice_price {ms : List (Move n p)} {c : Board n p}
    (b : Fin n) (leg : LegalPath c ms) (twice : Twice b.val ms)
    {g : Nat} (bound : EssentialLowerBound b.val p g) :
    2*g ≤ (belowMoves b ms).length := by
  obtain ⟨xs,ys,rfl,a,z⟩ := twice
  have ⟨lx,ly⟩ := (legalPath_append ..).mp leg
  have cost {u : Board n p} {ks} (lk : LegalPath u ks) (m : Covers b.val ks) :=
    bound _ _ (project_below b _ _ lk).1 (fun i => below_retains_visit i (m _ i.isLt))
  rw [below_length]
  have := cost lx a
  have := cost ly z
  omega

/-- An essential path covers the lowest b disks twice but cannot do so
for b+1. Partition all disks above b by which side of the completion
move pays for their projection. No assertion about the endpoints is used. -/
theorem two_side_price (c : Board n (p+2)) (ms : List (Move n (p+2))) (b : Fin n)
    (leg : LegalPath c ms) (all : ∀ i, Visits ms i)
    (twice : Twice b.val ms) (no : ¬ Twice (b.val+1) ms)
    {g : Nat} (small : EssentialLowerBound b.val (p+2) g)
    (f : Nat → Nat) (lower : ∀ j, EssentialLowerBound j (p+1) (f j)) :
    ∃ u v, b.val + 1 + u + v = n ∧ 2*g + 1 + f u + f v ≤ ms.length := by
  classical
  have sg := twice_price b leg twice small
  have pos : 0 < movesOf [b] ms := by
    obtain ⟨m,h,e⟩ := all b
    exact List.countP_pos_iff.mpr ⟨m,h,by simp [e]⟩
  obtain ⟨xs,m,ys,d,rfl,hb,hd,fix₁,fix₂,_,_⟩ := two_blockers c ms b leg all no
  obtain ⟨lx,lr⟩ := (legalPath_append ..).mp leg
  let j := n-(b.val+1)
  let index : Fin j → Fin n := fun i => ⟨b.val+1+i.val,by have := i.isLt; dsimp [j] at *; omega⟩
  let ds := (List.finRange j).map index
  have sorted : ds.Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i k hi hk lt; simpa [ds,index,Fin.lt_def] using lt
  have above (i) (h : i ∈ ds) : b < i := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    change b.val < b.val+1+u.val; omega
  let hit := fun i : Fin n => decide (Visits xs i)
  let left := ds.filter hit
  let right := ds.filter fun i => !hit i
  have high₁ (i) (h : i ∈ left) := above i (List.mem_filter.mp h).1
  have high₂ (i) (h : i ∈ right) := above i (List.mem_filter.mp h).1
  have a := fixed_price m.1 left (sorted.filter _) (fun i h => by have := high₁ i h; omega)
    c xs lx fix₁ (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) (lower _)
  have z := fixed_price d right (sorted.filter _) (fun i h => by have := high₂ i h; omega)
    _ ys lr.2 fix₂ (by
      intro i h
      have absent : ¬ Visits xs i := by simpa [hit] using (List.mem_filter.mp h).2
      obtain ⟨u,hu,e⟩ := all i
      rcases List.mem_append.mp hu with old | new
      · exact False.elim (absent ⟨u,old,e⟩)
      rcases List.mem_cons.mp new with eq | tail
      · subst u; have := high₂ i h; omega
      · exact ⟨u,tail,e⟩) (lower _)
  refine ⟨left.length,right.length,?_,?_⟩
  · have part := List.length_eq_countP_add_countP hit (l := ds)
    simp only [List.countP_eq_length_filter] at part
    have flip : (fun i => decide (¬ hit i = true)) = (fun i => !hit i) := by
      funext i; cases hit i <;> rfl
    rw [flip] at part
    change ds.length=left.length+right.length at part
    have len : ds.length=j := by simp [ds]
    dsimp [j] at len; omega
  · have px := side_price b left high₁ xs
    have py := side_price b right high₂ ys
    rw [below_length] at sg
    rw [movesOf_append] at pos
    simp only [List.length_append,List.length_cons]
    by_cases e : m.1 = b
    · simp [belowMoves,e] at sg
      omega
    · simp [belowMoves,show m.1.val < b.val by omega] at sg
      have nz : movesOf [b] (m::ys)=movesOf [b] ys := by simp [movesOf,e]
      omega

open FrameLevels IntervalBound

/-- Distinct disks that move in this segment, in increasing order. -/
noncomputable def active (ms : List (Move n p)) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun i => decide (Visits ms i))

private theorem active_price (c : Board n p) (ms : List (Move n p))
    (leg : LegalPath c ms) {g : Nat}
    (lb : EssentialLowerBound (active ms).length p g) : g ≤ ms.length := by
  classical
  have sorted : (active ms).Pairwise (· < ·) := by
    unfold active
    apply List.Pairwise.filter
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt; simpa [Fin.lt_def] using lt
  obtain ⟨ys,hy,_,cost,hit⟩ := replay (active ms).get (order_get _ sorted)
    (fun _ => True) id (fun _ _ _ _ e => e) _ _ leg (everywhere _ _ (fun _ _ => trivial))
  apply Nat.le_trans _ cost
  apply lb _ _ hy
  intro i
  apply hit
  have mem := List.get_mem (active ms) i
  unfold active at mem
  exact of_decide_eq_true (List.mem_filter.mp mem).2

private theorem active_lt (ms : List (Move n p)) (miss : ∃ i, ¬ Visits ms i) :
    (active ms).length < n := by
  classical
  obtain ⟨i,hi⟩ := miss
  have mem : i ∈ List.finRange n := List.mem_iff_get.mpr ⟨⟨i.val,by simp⟩,by simp⟩
  have sub : (active ms).Sublist (List.finRange n) := List.filter_sublist
  apply Nat.lt_of_not_ge
  intro h
  have eq := sub.eq_of_length_le (by simpa using h)
  rw [← eq] at mem
  exact hi (of_decide_eq_true (List.mem_filter.mp mem).2)

/-- Use the supporting line even when a side contains fewer than four disks. -/
private theorem segment_bound (j : Nat) (hj : 4 ≤ j)
    (c : Board n 5) (ms : List (Move n 5)) (leg : LegalPath c ms)
    (miss : ∃ i, ¬ Visits ms i)
    (ih : ∀ t, 4 ≤ t → t < n → EssentialLowerBound t 5 ((frameFive t + 9 + 3) / 4)) :
    costFive j + 9 + 2^j * (active ms).length ≤ 4*ms.length + 2^j*tet j := by
  by_cases big : 4 ≤ (active ms).length
  · have a := active_price c ms leg (ih _ big (active_lt ms miss))
    have b := five_support j (active ms).length
    omega
  · have room : 1 + tri (j-1) + (active ms).length + 1 ≤ tet j := by
      have := tet_mono (show 3 ≤ j-1 by omega)
      have triEq := tri_succ (j-1)
      have jump : tet j = tet (j-1) + tri j := by
        cases j with | zero => omega | succ _ => rfl
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at triEq
      have t : tet 3 = 10 := by decide
      omega
    have mult := Nat.mul_le_mul_right (2^j) room
    have pow : 8 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ j by omega)
    have cf := costFive_succ (j-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at cf
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, ← cf, Nat.mul_comm (active ms).length,
      Nat.mul_comm (tet j)] at mult
    omega

/-- At EVERY proper cut of a shortest essential path below the proposed
value, at least 2*tri(j)+3 disks move on just one side (level j+1).
The two counts of missing disks are disjoint since the path is essential. -/
theorem exclusive_lower (j e : Nat) (hj : 4 ≤ j) (size : n = tet (j+1)+e)
    (offset : e ≤ tri (j+2)) (c : Board n 5) (xs ys : List (Move n 5))
    (leg : LegalPath c (xs++ys)) (_all : ∀ i, Visits (xs++ys) i)
    (minimal : ∀ v : Board n 5, ∀ ms, LegalPath v ms → (∀ i, Visits ms i) →
      (xs++ys).length ≤ ms.length)
    (left : xs ≠ []) (right : ys ≠ [])
    (short : 4*(xs++ys).length < frameFive n + 9)
    (ih : ∀ t, 4 ≤ t → t < n → EssentialLowerBound t 5 ((frameFive t + 9 + 3) / 4)) :
    2 * tri j + 3 ≤ (n - (active xs).length) + (n - (active ys).length) := by
  have ⟨lx,ly⟩ := (legalPath_append ..).mp leg
  have miss₁ : ∃ i, ¬ Visits xs i := by
    apply Classical.byContradiction
    intro h
    have m := minimal c xs lx (fun i => Classical.byContradiction (fun no => h ⟨i,no⟩))
    have := List.length_pos_iff.mpr right
    rw [List.length_append] at m
    omega
  have miss₂ : ∃ i, ¬ Visits ys i := by
    apply Classical.byContradiction
    intro h
    have m := minimal _ ys ly (fun i => Classical.byContradiction (fun no => h ⟨i,no⟩))
    have := List.length_pos_iff.mpr left
    rw [List.length_append] at m
    omega
  have a := segment_bound j hj c xs lx miss₁ ih
  have b := segment_bound j hj _ ys ly miss₂ ih
  have eq : frameFive n = 2*costFive j + (j*2^(j+1)+1) + 2^(j+1)*e := by
    rw [size, five_level (j+1) e offset, costFive, costFour_succ]
  have ns : n = tet j + (tri j+j+1)+e := by rw [size, tet, tri_succ]
  have len := List.length_append (as := xs) (bs := ys)
  apply Classical.byContradiction
  intro bad
  have many : 2 * (tet j + j + e) ≤ (active xs).length + (active ys).length := by omega
  have p := Nat.mul_le_mul_left (2^j) many
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_add, Nat.mul_add,
    Nat.mul_add] at p
  rw [Nat.mul_add (2^j) (active xs).length] at p
  rw [Nat.pow_succ, Nat.mul_comm j, Nat.mul_comm (2^j) 2, Nat.mul_assoc,
    Nat.mul_assoc] at eq
  omega

/-- Disks absent on each side are disjoint and outside the common initial segment. -/
theorem exclusive_upper (b : Fin n) (xs ys : List (Move n p))
    (all : ∀ i, Visits (xs++ys) i) (left : Covers b.val xs) (right : Covers b.val ys) :
    (n - (active xs).length) + (n - (active ys).length) ≤ n-b.val := by
  classical
  let f := fun i : Fin n => decide (Visits xs i)
  let g := fun i : Fin n => decide (Visits ys i)
  let low := fun i : Fin n => decide (i.val < b.val)
  have cover (ds : List (Fin n)) :
      ds.length + (ds.filter low).length ≤ (ds.filter f).length + (ds.filter g).length := by
    induction ds with
    | nil => simp
    | cons i ds h =>
      have atLeast : Visits xs i ∨ Visits ys i := by
        obtain ⟨m,hm,e⟩ := all i
        rcases List.mem_append.mp hm with a|a
        · exact Or.inl ⟨m,a,e⟩
        · exact Or.inr ⟨m,a,e⟩
      by_cases hi : i.val < b.val
      · simp [low,f,g,hi,left i hi,right i hi] at h ⊢
        omega
      · rcases atLeast with l|r
        · simp [List.filter_cons,low,f,g,hi,l] at h ⊢
          split <;> first | omega | (rw [List.length_cons]; omega)
        · simp [List.filter_cons,low,f,g,hi,r] at h ⊢
          split <;> first | omega | (rw [List.length_cons]; omega)
  have incl : ((List.finRange b.val).map (belowIndex b)).Sublist ((List.finRange n).filter low) := by
    have take : (List.finRange n).take b.val = (List.finRange b.val).map (belowIndex b) := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left (Nat.le_of_lt b.isLt)]
      · intro i hi hj
        apply Fin.ext
        simp [belowIndex]
    have s := (List.take_sublist b.val (List.finRange n)).filter low
    rw [take] at s
    have equal : ((List.finRange b.val).map (belowIndex b)).filter low =
        (List.finRange b.val).map (belowIndex b) := List.filter_eq_self.mpr (by
        intro i hi
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
        exact decide_eq_true a.isLt)
    rwa [equal] at s
  have small := incl.length_le
  simp only [List.length_map,List.length_finRange] at small
  have bound := cover (List.finRange n)
  simp only [List.length_finRange] at bound
  have ax : (active xs).length ≤ n := by
    simpa using! (List.filter_sublist (p := f) (l := List.finRange n)).length_le
  have ay : (active ys).length ≤ n := by
    simpa using! (List.filter_sublist (p := g) (l := List.finRange n)).length_le
  change n + _ ≤ (active xs).length + (active ys).length at bound
  omega

theorem large_group_lower (j e : Nat) (hj : 4 ≤ j) (size : n = tet (j+1)+e)
    (offset : e ≤ tri (j+2)) (c : Board n 5) (ms : List (Move n 5)) (b : Fin n)
    (leg : LegalPath c ms) (all : ∀ i, Visits ms i)
    (minimal : ∀ v : Board n 5, ∀ ks, LegalPath v ks → (∀ i, Visits ks i) →
      ms.length ≤ ks.length)
    (short : 4*ms.length < frameFive n + 9)
    (ih : ∀ t, 4 ≤ t → t < n → EssentialLowerBound t 5 ((frameFive t + 9 + 3) / 4))
    (twice : Twice b.val ms) (positive : 0 < b.val) :
    2 * tri j + 3 ≤ n - b.val := by
  obtain ⟨xs,ys,rfl,a,z⟩ := twice
  have proper (u : List (Move n 5)) (h : Covers b.val u) : u ≠ [] := by
    intro eq
    subst u
    simpa [Visits] using h ⟨0,by omega⟩ positive
  have lo := exclusive_lower j e hj size offset c xs ys leg all minimal
    (proper xs a) (proper ys z) short ih
  exact Nat.le_trans lo (exclusive_upper b xs ys all a z)

/-- Move the extra smallest disk to a specified peg, if needed. -/
private theorem prepareSmallest (v : Board (n+1) 3) (Q : Fin 3) :
    ∃ xs, LegalPath v xs ∧ xs.length ≤ 1 ∧ run v xs 0 = Q ∧
      ∀ i : Fin n, run v xs i.succ = v i.succ := by
  by_cases h : v 0 = Q
  · exact ⟨[],trivial,by simp,h,fun _ => rfl⟩
  refine ⟨[(0,Q)],⟨⟨h,fun i hi => ?_⟩,trivial⟩,by simp,?_,?_⟩
  · exact absurd hi (Fin.not_lt_zero _)
  · simp [run,place]
  · intro i
    simp [run,place,Fin.succ_ne_zero]

/-- A three-peg path lifts through deletion of the smallest disk with at most
one move per original step and one final placement of the extra disk. -/
theorem lift_smallest (c : Board n 3) (ms : List (Move n 3)) (h : LegalPath c ms)
    (v : Board (n+1) 3) (proj : ∀ i : Fin n, v i.succ = c i) (Q : Fin 3) :
    ∃ xs, LegalPath v xs ∧ xs.length ≤ 2 * ms.length + 1 ∧ run v xs 0 = Q ∧
      ∀ i : Fin n, run v xs i.succ = run c ms i := by
  induction ms generalizing c v with
  | nil =>
    obtain ⟨xs,leg,len,z,tail⟩ := prepareSmallest v Q
    exact ⟨xs,leg,by simpa using len,z,fun i => (tail i).trans (proj i)⟩
  | cons m ms ih =>
    obtain ⟨d,T⟩ := m
    obtain ⟨⟨ne,ok⟩,rest⟩ := h
    obtain ⟨R,rp,rt⟩ := spare_peg (by decide) (c d) T
    obtain ⟨ys,leg,len,z,tail⟩ := prepareSmallest v R
    let w := run v ys
    have hw (i : Fin n) : w i.succ = c i := (tail i).trans (proj i)
    have can : Legal w (d.succ,T) := by
      refine ⟨by simpa only [hw] using show c d ≠ T from ne,?_⟩
      intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · intro _
        change w 0 ≠ w d.succ ∧ w 0 ≠ T
        rw [hw,show w 0 = R from z]
        exact ⟨rp,rt⟩
      · intro lt
        change w k.succ ≠ w d.succ ∧ w k.succ ≠ T
        rw [hw,hw]
        exact ok k (Fin.succ_lt_succ_iff.mp lt)
    have hp (i : Fin n) : place w d.succ T i.succ = place c d T i := by
      simp [place,hw]
    obtain ⟨xs,lx,nx,endx,pr⟩ := ih _ rest _ hp
    refine ⟨ys ++ (d.succ,T)::xs,(legalPath_append ..).mpr ⟨leg,can,lx⟩,?_,?_,?_⟩
    · simp only [List.length_append,List.length_cons]
      omega
    · rw [run_append]
      exact endx
    · intro i
      rw [run_append]
      exact pr i

/-- If all but the smallest have actually gathered in at most their three-peg
budget, the omitted move count plus half the price pays for the full gathering. -/
theorem residual_price (c : Board n 3) (ms : List (Move n 3)) (leg : LegalPath c ms)
    (v : Board (n+1) 3) (proj : ∀ i : Fin n, v i.succ = c i) (Q : Fin 3)
    (endc : ∀ i, run c ms i = Q) (budget : ms.length + 1 ≤ 2^n)
    (H : Nat) (lower : ∀ xs, LegalPath v xs → (∀ i, run v xs i = Q) → H ≤ xs.length) :
    H ≤ ms.length + 2^n := by
  obtain ⟨xs,lx,nx,z,pr⟩ := lift_smallest c ms leg v proj Q
  have endv (i : Fin (n+1)) : run v xs i = Q :=
    Fin.cases z (fun k => (pr k).trans (endc k)) i
  have bound := lower xs lx endv
  omega

end Hanoi.GrosuCut

end ModHanoiGrosuCut

section ModHanoiGrosu

/-! Essential paths for the four- and five-peg estimates used at the cutoff.
The splitting inequality is Lemma 11 of Grosu (Chen and Shen, Corollary 1). -/
namespace Hanoi.Grosu
open Essential FrameLevels IntervalBound
variable {n p a b G : Nat}

theorem ranks_sorted (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simpa using lt

/-- Count the ranks missed by a path shorter than a known essential bound,
within an arbitrary sorted list of candidate disks. -/
private theorem missing_disks (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (bound : EssentialLowerBound a p G) (c : Board n p) (ms : List (Move n p))
    (legal : LegalPath c ms) (short : ms.length < G) :
    ∃ missing : List (Fin n), missing.Pairwise (· < ·) ∧
      (∀ d, d ∈ missing ↔ d ∈ ds ∧ ¬ Visits ms d) ∧ ds.length < a+missing.length := by
  classical
  let hit := fun i : Fin n => decide (Visits ms i)
  let active := ds.filter hit
  let missing := ds.filter (fun i => !hit i)
  have few : active.length < a := by
    apply Nat.lt_of_not_ge
    intro many
    obtain ⟨ys,hy,_,cost,vis⟩ := replay active.get (order_get active (sorted.filter _))
      (fun _ => True) id (fun _ _ _ _ e => e) c ms legal (everywhere _ _ (fun _ _ => trivial))
    have lower := bound.mono many _ ys hy (fun i => vis i
      (of_decide_eq_true (List.mem_filter.mp (List.get_mem active i)).2))
    omega
  have sizes := List.length_eq_countP_add_countP hit (l := ds)
  simp only [List.countP_eq_length_filter] at sizes
  have flip : (fun d => decide (¬hit d = true)) = (fun d => !hit d) := by
    funext d; cases hit d <;> rfl
  rw [flip] at sizes
  refine ⟨missing,sorted.filter _,fun d => ?_,by dsimp [missing,active] at *; omega⟩
  simp [missing,hit]

/-- Remove the middle move from a putatively short path. Each half is
shorter than G. Among the remaining disks choose the smallest one missed by
either half. In that half it blocks a peg for all disks missed by the other. -/
theorem split_essential (full : EssentialLowerBound a (p+2) G)
    (reduced : EssentialLowerBound b (p+1) G) (apos : 0 < a) (bpos : 0 < b) :
    EssentialLowerBound (a+b) (p+2) (2*G) := by
  intro c ms legal all
  apply Nat.le_of_not_gt
  intro short
  have nonempty : ms ≠ [] := by
    intro eq
    obtain ⟨m,hm,_⟩ := all ⟨0,by omega⟩
    simp [eq] at hm
  let xs := ms.take (ms.length/2)
  let rest := ms.drop (ms.length/2)
  have split : xs++rest=ms := List.take_append_drop ..
  have positive : 0 < ms.length := List.length_pos_iff.mpr nonempty
  have restLen : rest.length=ms.length-ms.length/2 := List.length_drop
  obtain ⟨mid,ys,eq⟩ : ∃ mid ys, rest=mid::ys := by
    cases h : rest with
    | nil => rw [h] at restLen; simp at restLen; omega
    | cons m ms => exact ⟨m,ms,rfl⟩
  rw [eq] at split restLen
  simp only [List.length_cons] at restLen
  have frontLen : xs.length=min (ms.length/2) ms.length := List.length_take
  have parts := (legalPath_append ..).mp (split ▸ legal)
  let ds := (List.finRange (a+b)).erase mid.1
  have sorted := (ranks_sorted (a+b)).erase mid.1
  have memMid : mid.1 ∈ List.finRange (a+b) := List.mem_iff_get.mpr ⟨⟨mid.1,by simp⟩,by simp⟩
  have size : ds.length=a+b-1 := by simp [ds,List.length_erase_of_mem memMid]
  have nodup := (ranks_sorted (a+b)).imp (fun h => Fin.ne_of_lt h)
  have either (d : Fin (a+b)) (hd : d ∈ ds) : Visits xs d ∨ Visits ys d := by
    obtain ⟨m,hm,e⟩ := all d
    rw [←split] at hm
    rcases List.mem_append.mp hm with h | h
    · exact Or.inl ⟨m,h,e⟩
    · rcases List.mem_cons.mp h with rfl | h
      · have distinct := ((List.Nodup.mem_erase_iff nodup).mp hd).1
        exact False.elim (distinct e.symm)
      · exact Or.inr ⟨m,h,e⟩
  obtain ⟨left,ls,lmem,lc⟩ := missing_disks ds sorted full c xs parts.1 (by omega)
  obtain ⟨right,rs,rmem,rc⟩ := missing_disks ds sorted full _ ys parts.2.2 (by omega)
  have manyL : b ≤ left.length := by omega
  have manyR : b ≤ right.length := by omega
  let l := left.get ⟨0,by omega⟩
  let r := right.get ⟨0,by omega⟩
  have lh := (lmem l).mp (List.get_mem _ _)
  have rh := (rmem r).mp (List.get_mem _ _)
  have leFirst {ds : List (Fin (a+b))} (ss : ds.Pairwise (· < ·)) (pos : 0 < ds.length) :
      ∀ d ∈ ds, ds.get ⟨0,pos⟩ ≤ d := by
    intro d hd
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hd
    by_cases zero : i.val=0
    · have eq : i=⟨0,pos⟩ := Fin.ext zero
      rw [eq]; exact Fin.le_refl _
    · exact Fin.le_of_lt (order_get ds ss ⟨0,pos⟩ i (by change 0 < i.val; omega))
  by_cases lt : l < r
  · have lower := behind_fixed l right rs (fun d hd => Fin.lt_of_lt_of_le lt (leFirst rs _ d hd))
      c xs parts.1 lh.2 (fun d hd => (either d ((rmem d).mp hd).1).resolve_right ((rmem d).mp hd).2)
      reduced manyR
    omega
  · have different : r ≠ l := by
      intro e
      have moved := (either l lh.1).resolve_left lh.2
      rw [←e] at moved
      exact rh.2 moved
    have lt' : r < l := by omega
    have lower := behind_fixed r left ls (fun d hd => Fin.lt_of_lt_of_le lt' (leFirst ls _ d hd))
      _ ys parts.2.2 rh.2 (fun d hd => (either d ((lmem d).mp hd).1).resolve_left ((lmem d).mp hd).2)
      reduced manyL
    omega


theorem distinct_count {α : Type} [DecidableEq α] (ds xs : List α)
    (nodup : ds.Nodup) (sub : ∀ d ∈ ds, d ∈ xs) : ds.length ≤ xs.length := by
  induction xs generalizing ds with
  | nil =>
    cases ds with
    | nil => exact Nat.zero_le _
    | cons d ds => have := sub d List.mem_cons_self; contradiction
  | cons x xs ih =>
    have shorter := ih (ds.erase x) (nodup.erase _) (by
      intro d hd
      obtain ⟨ne,mem⟩ := nodup.mem_erase_iff.mp hd
      exact (List.mem_cons.mp (sub d mem)).resolve_left ne)
    by_cases mem : x ∈ ds
    · rw [List.length_erase_of_mem mem] at shorter
      simp only [List.length_cons]; omega
    · simpa [List.erase_of_not_mem mem] using Nat.le_succ_of_le shorter

theorem disk_count (n p : Nat) : EssentialLowerBound n p n := by
  intro c ms legal all
  have h := distinct_count (List.finRange n) (ms.map Prod.fst)
    ((ranks_sorted n).imp (fun h => Fin.ne_of_lt h)) (fun d _ => List.mem_map.mpr (all d))
  simpa using h

private theorem weaken {n p A B : Nat} (h : EssentialLowerBound n p A) (le : B ≤ A) :
    EssentialLowerBound n p B :=
  fun c ms legal all => Nat.le_trans le (h c ms legal all)

/-- A triangular block of larger disks pays for either step of the
five-peg induction, using the four-peg essential lower bound. -/
private theorem triangular_block (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (m : Nat) (large : 6 ≤ m) : EssentialLowerBound (tri m) 4 ((2*m+2)*2^(m-6)) := by
  have size := tri_mono large
  apply weaken (four (tri m) (Nat.le_trans (by decide : 3 ≤ tri 6) size))
  have value := four_formula m 0 (Nat.zero_le _)
  simp only [Nat.add_zero,IntervalBound.four,ite_eq_right (show m ≠ 0 by omega)] at value
  rw [value]
  have pow : 2^m=64*2^(m-6) := by conv => lhs; rw [show m=6+(m-6) by omega,Nat.pow_add]
  have coeff := Nat.mul_le_mul_right (2^(m-6)) (show 4*(2*m+2) ≤ (m-1)*64 by omega)
  rw [Nat.mul_assoc 4] at coeff
  rw [pow,←Nat.mul_assoc]; omega

/-- Grosu's two induction cases at five pegs. At the top of a level we
reuse its t=0 estimate. At lower positions we descend to (m-1,t+1). -/
theorem five_level_essential (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (m : Nat) (large : 6 ≤ m) (t : Nat) (slot : t ≤ m) :
    EssentialLowerBound (tet m+tri t+1) 5 ((m+t)*2^(m-6)) := by
  induction large generalizing t with
  | refl =>
    apply weaken (disk_count _ _)
    have size : tet 6=56 := by decide
    simp only [size,Nat.sub_self,Nat.pow_zero,Nat.mul_one]; omega
  | @step m large ih =>
    change 6 ≤ m at large
    let q := 2^(m-6)
    have pow : 2^((m+1)-6)=2*q := by
      rw [show m+1-6=(m-6)+1 by omega,Nat.pow_succ]; exact Nat.mul_comm _ _
    have pos := tri_mono large
    have plenty : 0 < tri m := Nat.lt_of_lt_of_le (by decide : 0 < tri 6) pos
    have fourBlock := triangular_block four m large
    have pay (u : Nat) (h : u ≤ m+1) : EssentialLowerBound (tri m) 4 ((m+1+u)*q) :=
      weaken fourBlock (Nat.mul_le_mul_right _ (by omega))
    have small (u : Nat) (hu : u < m) :
        EssentialLowerBound (tet (m+1)+tri u+1) 5 ((m+1+u)*(2*q)) := by
      have lower := ih (u+1) (by omega)
      rw [show m+(u+1)=m+1+u by omega] at lower
      have step := split_essential lower (pay u (by omega)) (by omega) plenty
      have room : (tet m+tri (u+1)+1)+tri m ≤ tet (m+1)+tri u+1 := by
        simp only [tet,tri_succ]; omega
      rw [show (m+1+u)*(2*q)=2*((m+1+u)*q) by ac_rfl]
      exact step.mono room
    rw [pow]
    by_cases low : t < m
    · exact small t low
    · have zero := small 0 (by omega)
      change EssentialLowerBound (tet (m+1)+0+1) 5 ((m+1+0)*(2*q)) at zero
      simp only [Nat.add_zero] at zero
      have pref := weaken zero (Nat.le_trans (Nat.mul_le_mul_right q (show m+1+t ≤ (m+1)*2 by omega))
        (Nat.le_of_eq (Nat.mul_assoc ..)))
      have step := split_essential pref (pay t slot) (by omega) plenty
      have room : (tet (m+1)+1)+tri m ≤ tet (m+1)+tri t+1 := by
        have := tri_mono (show m ≤ t by omega); omega
      rw [show (m+1+t)*(2*q)=2*((m+1+t)*q) by ac_rfl]
      exact step.mono room

/-- The five-peg premise used by the cutoff, derived from the four-peg
essential lower bound. The terminal slot is m=t=w-1. -/
theorem five_tetrahedral (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (w : Nat) (large : 7 ≤ w) : EssentialLowerBound (tet w) 5 ((w-1)*2^(w-6)) := by
  obtain ⟨m,rfl⟩ : ∃ m, w=m+1 := ⟨w-1,by omega⟩
  have atEnd := five_level_essential four m (by omega) m (Nat.le_refl _)
  have room : tet m + tri m + 1 ≤ tet (m+1) := by rw [tet,tri_succ]; omega
  have eq : (m+1-1)*2^(m+1-6)=(m+m)*2^(m-6) := by
    rw [show m+1-1=m by omega,show m+1-6=(m-6)+1 by omega,Nat.pow_succ,Nat.add_mul,←Nat.mul_assoc]; omega
  rw [eq]; exact atEnd.mono room


/-- For three through six disks the sharp four-peg lower bound is just
one move per disk. -/
theorem four_small (y : Nat) (lo : 3 ≤ y) (hi : y ≤ 6) :
    EssentialLowerBound y 4 ((frameFour y+7)/4) := by
  let e := y-3
  have value := four_level 2 e (by dsimp [e]; omega)
  change frameFour (3+e)=5+4*e at value
  rw [show 3+e=y by dsimp [e]; omega] at value
  apply weaken (disk_count _ _)
  dsimp [e] at value; omega

/-- Integer form of Grosu's Lemma 15. -/
theorem four_successor (k : Nat) (big : 2 ≤ k) : frameFour (k+1)+1 ≤ 2*frameFour k := by
  obtain ⟨v,e,coord,slot,_⟩ := coordinates k
  have now := four_level v e (by omega)
  have next := four_level v (e+1) (by omega)
  rw [←Nat.add_assoc,coord,Nat.mul_succ] at next
  rw [coord] at now
  have price := four_formula v e slot
  rw [coord] at price
  have nonzero : v ≠ 0 := by
    intro eq; subst v; have : e=0 := by omega
    subst e; change 0=k at coord; omega
  have enough : 1 ≤ v-1+e := by
    by_cases one : v=1
    · subst v; change 1+e=k at coord; omega
    · omega
  simp only [IntervalBound.four,ite_eq_right nonzero] at price
  have lower := Nat.mul_le_mul_right (2^v) enough
  rw [Nat.one_mul] at lower
  omega

/-- The empty-spare-peg case in the proof of Theorem 5. At a largest-disk
move all smaller disks occupy one peg. From this tower the next smaller
disk must be reached on at least one side of the cut. -/
theorem four_one_stack {k : Nat} (pos : 1 ≤ k) (four : TowerLowerBound (k+1) 4 (frameFour (k+1)))
    (c : Board (k+2) 4) (xs ys : List (Move (k+2) 4)) (dst R : Fin 4)
    (legal : LegalPath c (xs++(Fin.last (k+1),dst)::ys))
    (stack : belowBoard (Fin.last (k+1)) (run c xs) = fun _ => R)
    (second : Visits (xs++(Fin.last (k+1),dst)::ys) (belowIndex (Fin.last (k+1)) (Fin.last k))) :
    (frameFour (k+2)+7)/4 ≤ (xs++(Fin.last (k+1),dst)::ys).length := by
  let b := Fin.last (k+1)
  let s := Fin.last k
  have parts := (legalPath_append ..).mp legal
  obtain ⟨hl,atCut⟩ := project_below b c xs parts.1
  obtain ⟨hr,_⟩ := project_below b _ ys parts.2.2
  rw [below_place_dropped b b (Nat.lt_irrefl _) _ dst,←atCut] at hr
  have path := (legalPath_append ..).mpr ⟨hl,hr⟩
  have hit : Visits (belowMoves b xs++belowMoves b ys) s := by
    obtain ⟨m,hm,eq⟩ := second
    have side : Visits xs (belowIndex b s) ∨ Visits ys (belowIndex b s) := by
      rcases List.mem_append.mp hm with h | h
      · exact Or.inl ⟨_,h,eq⟩
      · rcases List.mem_cons.mp h with rfl | h
        · have ne : belowIndex b s < b := s.isLt
          exact False.elim (Fin.ne_of_lt ne eq.symm)
        · exact Or.inr ⟨_,h,eq⟩
    rcases side with h | h
    · obtain ⟨m,hm,eq⟩ := below_retains_visit (b := b) s h
      exact ⟨m,List.mem_append_left _ hm,eq⟩
    · obtain ⟨m,hm,eq⟩ := below_retains_visit (b := b) s h
      exact ⟨m,List.mem_append_right _ hm,eq⟩
  have tower : run (belowBoard b c) (belowMoves b xs) = fun _ => R := atCut.trans stack
  have prep : Reach (run (belowBoard b c) (belowMoves b xs) ∘ id) (fun _ => R) 0 := by
    rw [tower]; exact Reach.refl _
  have cost := tower_at_visit id (fun _ _ h => h) _ _ _ path hit R prep four
  have left := belowMoves_length_le b xs
  have right := belowMoves_length_le b ys
  have step : frameFour (k+2)+1 ≤ 2*frameFour (k+1) := four_successor (k+1) (by omega)
  simp only [List.length_append,List.length_cons]
  omega


theorem stationary_of_zero (d : Fin n) (c : Board n p) (ms : List (Move n p))
    (zero : movesOf [d] ms=0) : run c ms d=c d := by
  apply run_stationary
  simpa [movesOf,List.countP_eq_zero] using zero

/-- Before a cut a disk with just one move is either on its initial peg
or already on its final peg. -/
private theorem single_at_cut (d : Fin n) (c : Board n p) (xs ys : List (Move n p))
    (one : movesOf [d] (xs++ys)=1) : run c xs d=c d ∨ run c xs d=run c (xs++ys) d := by
  by_cases zero : movesOf [d] xs=0
  · exact Or.inl (stationary_of_zero _ _ _ zero)
  · have split : movesOf [d] xs+movesOf [d] ys=1 := by simpa [movesOf] using one
    rw [run_append]
    exact Or.inr (stationary_of_zero _ _ _ (by omega)).symm

private theorem one_move (d : Fin n) (c : Board n p) (ms : List (Move n p))
    (vis : Visits ms d) (one : movesOf [d] ms=1) :
    ∃ xs dst ys, ms=xs++(d,dst)::ys ∧ run c xs d=c d ∧ run c ms d=dst := by
  obtain ⟨xs,dst,ys,rfl,idle⟩ := first_disk_move d ms vis
  have tail : movesOf [d] ys=0 := by
    have count : movesOf [d] xs+(movesOf [d] ys+1)=1 := by
      simpa [movesOf,List.countP_append,List.countP_cons] using one
    omega
  refine ⟨xs,dst,ys,rfl,run_stationary _ _ _ idle,?_⟩
  rw [run_append,run,stationary_of_zero _ _ _ tail]; simp [place]

private def edge (a b : Fin p) : Nat × Nat :=
  if a.val < b.val then (a.val,b.val) else (b.val,a.val)

private def pegPairs : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => pegPairs k ++ (List.range k).map (fun a => (a,k))

private theorem pairs_length (k : Nat) : (pegPairs (k+1)).length=tri k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pegPairs,List.length_append,List.length_map,List.length_range,ih,tri_succ]; omega

private theorem pair_mem {a b : Nat} (lt : a < b) (p : Nat) (room : b < p) : (a,b) ∈ pegPairs p := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [pegPairs]
    by_cases last : b=p
    · subst b; exact List.mem_append_right _ (List.mem_map.mpr ⟨a,List.mem_range.mpr lt,rfl⟩)
    · exact List.mem_append_left _ (ih (by omega))

theorem single_changes (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (d : Fin n) (vis : Visits ms d) (one : movesOf [d] ms=1) : c d ≠ run c ms d := by
  obtain ⟨xs,dst,ys,eq,src,last⟩ := one_move d c ms vis one
  have h := ((legalPath_append c xs ((d,dst)::ys)).mp (eq ▸ legal)).2.1.1
  simpa only [src,last] using h

private theorem singles_distinct (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (i j : Fin n) (vis : Visits ms j) (lt : i < j) (si : movesOf [i] ms=1) (sj : movesOf [j] ms=1) :
    edge (c i) (run c ms i) ≠ edge (c j) (run c ms j) := by
  obtain ⟨xs,dst,ys,eq,src,last⟩ := one_move j c ms vis sj
  have move := ((legalPath_append c xs ((j,dst)::ys)).mp (eq ▸ legal)).2.1
  have atCut := single_at_cut i c xs ((j,dst)::ys) (eq ▸ si)
  rw [←eq] at atCut
  have clear := move.2 i lt
  rw [src,←last] at clear
  have pairs (a b u v : Fin p) (eq : edge a b=edge u v) : (a=u ∨ a=v) ∧ (b=u ∨ b=v) := by
    by_cases h : a.val < b.val <;> by_cases t : u.val < v.val <;> simp_all [edge,Fin.ext_iff]
  intro same
  obtain ⟨start,finish⟩ := pairs _ _ _ _ same
  rcases atCut with h | h <;> rw [h] at clear
  · exact start.elim clear.1 clear.2
  · exact finish.elim clear.1 clear.2

theorem one_move_unique {c : Board n p} {ms : List (Move n p)} (legal : LegalPath c ms)
    {i j : Fin n} (src : c i=c j) (dst : run c ms i=run c ms j)
    (si : movesOf [i] ms=1) (sj : movesOf [j] ms=1) : i=j := by
  have visit (d : Fin n) (one : movesOf [d] ms=1) : Visits ms d := by
    obtain ⟨m,hm,h⟩ := List.countP_pos_iff.mp (show 0 < movesOf [d] ms by omega)
    exact ⟨m,hm,by simpa using h⟩
  by_cases ij : i < j
  · exact False.elim ((singles_distinct c ms legal i j (visit j sj) ij si sj) (by rw [src,dst]))
  by_cases ji : j < i
  · exact False.elim ((singles_distinct c ms legal j i (visit i si) ji sj si) (by rw [src,dst]))
  omega

/-- Every selected disk moves twice except for the explicitly counted
single-move disks. Other disks may remain stationary. -/
theorem twice_minus_singles (ms : List (Move n p)) (ds : List (Fin n)) (nd : ds.Nodup)
    (all : ∀ d ∈ ds, Visits ms d) :
    2*ds.length ≤ movesOf ds ms+(ds.filter (fun d => decide (movesOf [d] ms=1))).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have tail := ih (List.nodup_cons.mp nd).2 (fun u hu => all u (List.mem_cons_of_mem _ hu))
    obtain ⟨m,hm,e⟩ := all d List.mem_cons_self
    have paid : 0 < movesOf [d] ms := List.countP_pos_iff.mpr ⟨m,hm,by simp [e]⟩
    rw [movesOf_cons ms d ds nd]
    by_cases h : movesOf [d] ms=1
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [List.length_cons]; omega
    · rw [List.filter_cons_of_neg (by simpa using h)]
      simp only [List.length_cons]; omega

/-- At most one singly moved disk uses each unordered peg pair. -/
theorem singles_count (n p : Nat) (c : Board n (p+1)) (ms : List (Move n (p+1)))
    (legal : LegalPath c ms) (all : ∀ i, Visits ms i) :
    ((List.finRange n).filter (fun d => decide (movesOf [d] ms=1))).length ≤ tri p := by
  let allDisks := List.finRange n
  let one := fun d => decide (movesOf [d] ms=1)
  let singles := allDisks.filter one
  let label := fun d => edge (c d) (run c ms d)
  have unique : (singles.map label).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ((ranks_sorted n).filter one)
    intro i j hi hj lt
    exact singles_distinct c ms legal i j (all j) lt (of_decide_eq_true (List.mem_filter.mp hi).2)
      (of_decide_eq_true (List.mem_filter.mp hj).2)
  have count := distinct_count (singles.map label) (pegPairs (p+1)) unique (by
    intro pair hp
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    have ne := single_changes c ms legal d (all d) (of_decide_eq_true (List.mem_filter.mp hd).2)
    unfold label edge
    split
    · rename_i lt; exact pair_mem lt _ (run c ms d).isLt
    · rename_i ge
      exact pair_mem (by simp [Fin.ext_iff] at ne; omega) _ (c d).isLt)
  simp only [List.length_map,pairs_length] at count
  exact count

/-- Subtract the available single-move discounts from two moves per disk. -/
theorem twice_minus_pairs (n p : Nat) : EssentialLowerBound n (p+1) (2*n-tri p) := by
  intro c ms legal all
  let allDisks := List.finRange n
  let one := fun d => decide (movesOf [d] ms=1)
  let singles := allDisks.filter one
  have count : singles.length ≤ tri p := singles_count n p c ms legal all
  have bound := twice_minus_singles ms allDisks ((ranks_sorted n).imp Fin.ne_of_lt) (fun d _ => all d)
  have steps : movesOf allDisks ms ≤ ms.length := List.countP_le_length
  change 2*(List.finRange n).length ≤ movesOf allDisks ms+singles.length at bound
  rw [List.length_finRange] at bound; omega

theorem four_twice_minus_six (n : Nat) : EssentialLowerBound n 4 (2*n-6) :=
  twice_minus_pairs n 3

theorem four_through_ten (y : Nat) (lo : 3 ≤ y) (hi : y ≤ 10) :
    EssentialLowerBound y 4 ((frameFour y+7)/4) := by
  by_cases small : y ≤ 6
  · exact four_small y lo small
  let e := y-6
  have value := four_level 3 e (by dsimp [e]; omega)
  change frameFour (6+e)=17+8*e at value
  rw [show 6+e=y by dsimp [e]; omega] at value
  apply weaken (four_twice_minus_six y)
  dsimp [e] at value; omega


/-- Remaining part of Grosu's four-peg lower bound. With the tower
bound available, it suffices to treat 11 or more disks and paths where
the smaller disks occupy both free pegs at every largest-disk move. -/
theorem four_essential_of_two_stacks
    (four : ∀ y, TowerLowerBound y 4 (frameFour y))
    (twoStacks : ∀ k, 11 ≤ k+2 → ∀ (c : Board (k+2) 4) (ms : List (Move (k+2) 4)),
      LegalPath c ms → (∀ d, Visits ms d) →
      (∀ xs dst ys, ms=xs++(Fin.last (k+1),dst)::ys → ∀ R : Fin 4,
        belowBoard (Fin.last (k+1)) (run c xs) ≠ fun _ => R) →
      (frameFour (k+2)+7)/4 ≤ ms.length) :
    ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4) := by
  intro y lo
  by_cases small : y ≤ 10
  · exact four_through_ten y lo small
  obtain ⟨k,rfl⟩ : ∃ k, y=k+2 := ⟨y-2,by omega⟩
  intro c ms legal all
  by_cases stack : ∃ xs dst ys R, ms=xs++(Fin.last (k+1),dst)::ys ∧
      belowBoard (Fin.last (k+1)) (run c xs)=fun _ => R
  · obtain ⟨xs,dst,ys,R,rfl,atCut⟩ := stack
    exact four_one_stack (by omega) (four _) c xs ys dst R legal atCut (all _)
  · exact twoStacks k (by omega) c ms legal all (fun xs dst ys eq R same => stack ⟨xs,dst,ys,R,eq,same⟩)

end Hanoi.Grosu

end ModHanoiGrosu

section ModHanoiBousch

/-! The integer level weights in Bousch's four-peg distance theorem
(Grosu, Theorem 7). Ranks start at zero. -/
namespace Hanoi.Grosu
open FrameLevels IntervalBound Essential

/-- Cumulative weight of a consecutive initial segment of ranks. -/
def rankSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rankSum f n + f n

/-- Rank i in level v has untruncated weight 2^v, the increase from
i to i+1 disks in the four-peg split recurrence. -/
noncomputable def weight (L i : Nat) := min (2^L) (frameFour (i+1)-frameFour i)

theorem weight_at (L v e : Nat) (slot : e ≤ v) : weight L (tri v+e)=min (2^L) (2^v) := by
  have next := four_level v (e+1) (by omega)
  rw [←Nat.add_assoc,Nat.mul_succ] at next
  simp only [weight,next,four_level v e (by omega : e ≤ v+1)]
  congr 1; rw [←Nat.add_assoc,Nat.add_sub_cancel_left]

private theorem level_order {v e w k : Nat} (le : tri v+e ≤ tri w+k) (fit : k ≤ w) : v ≤ w := by
  apply Nat.le_of_not_gt
  intro h
  have bound := tri_mono (show w+1 ≤ v by omega)
  rw [tri_succ] at bound; omega

theorem weight_mono (L : Nat) {i j : Nat} (le : i ≤ j) : weight L i ≤ weight L j := by
  obtain ⟨v,e,rfl,slot,_⟩ := coordinates i
  obtain ⟨w,k,rfl,fit,_⟩ := coordinates j
  rw [weight_at _ _ _ slot,weight_at _ _ _ fit]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (level_order le fit)
  omega

/-- Bousch's level penalty written without signed subtraction:
penalty L + 2^L = L * 2^L + 1. -/
def penalty (L : Nat) := L*2^L+1-2^L

theorem penalty_eq_cost (L : Nat) : penalty L=costFour L := by
  cases L with
  | zero => rfl
  | succ v => rw [costFour_succ]; simp [penalty,Nat.succ_mul]; omega

theorem mass_tail (L e : Nat) : rankSum (weight L) (tri L+e)=penalty L+e*2^L := by
  have initial (n : Nat) (hn : n ≤ tri L) : rankSum (weight L) n=frameFour n := by
    induction n with
    | zero => exact (four_level 0 0 (by decide)).symm
    | succ n ih =>
      obtain ⟨v,k,coord,slot,_⟩ := coordinates n
      have vl : v ≤ L := level_order (by omega : tri v+k ≤ tri L+0) (Nat.zero_le _)
      have pow := Nat.pow_le_pow_right (by decide : 0 < 2) vl
      have base := four_level v k (by omega)
      have next := four_level v (k+1) (by omega)
      rw [←Nat.add_assoc,Nat.mul_succ,coord] at next
      rw [coord] at base
      rw [rankSum,ih (by omega),←coord,weight_at _ _ _ slot,Nat.min_eq_right pow,coord,next,base]
      omega
  induction e with
  | zero => simpa [penalty_eq_cost] using (initial (tri L) (Nat.le_refl _)).trans
              (show frameFour (tri L)=costFour L by simpa using four_level L 0 (Nat.zero_le _))
  | succ e ih =>
    obtain ⟨v,k,coord,slot,_⟩ := coordinates (tri L+e)
    have lv := level_order (by omega : tri L+0 ≤ tri v+k) slot
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) lv
    change rankSum (weight L) (tri L+e) + weight L (tri L+e)=_
    rw [ih,←coord,weight_at _ _ _ slot,Nat.min_eq_left pow,Nat.succ_mul]; omega

/-- One level suffices for the two-set inequality (Grosu, Lemma 10).
The first n ranks minimize the total weight among n distinct ranks. -/
theorem partition_level (n : Nat) : ∃ L, frameFour (n+3) + 8*penalty L ≤ 4*rankSum (weight L) n + 5 := by
  obtain ⟨v,k,eq,slot,_⟩ := coordinates (n+2)
  by_cases low : v < 2
  · have bound := tri_mono (show v+1 ≤ 2 by omega)
    rw [tri_succ] at bound; change _ ≤ 3 at bound
    have h : n=0 := by omega
    subst n; exact ⟨0,by have := four_level 2 0 (by decide); change frameFour 3=5 at this; simp [this,penalty,rankSum]⟩
  obtain ⟨L,rfl⟩ : ∃ L, v=L+2 := ⟨v-2,by omega⟩
  refine ⟨L,?_⟩
  have index := eq
  rw [tri_succ (L+1),tri_succ L] at index
  let e := n-tri L
  have coord : tri L+e=n := by dsimp [e]; omega
  have value := four_level (L+2) (k+1) (by omega)
  rw [←Nat.add_assoc,eq,costFour_succ] at value
  change frameFour (n+3)=(L+1)*2^(L+2)+1+2^(L+2)*(k+1) at value
  have penaltyId : penalty L+2^L=L*2^L+1 := by
    cases L with
    | zero => rfl
    | succ l => simp [penalty,Nat.succ_mul]; omega
  have exactSize : e=L+L+k+1 := by dsimp [e]; omega
  rw [value,←coord,mass_tail,exactSize]
  rw [Nat.pow_add]; simp only [Nat.reducePow,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  rw [←Nat.mul_assoc L, Nat.mul_right_comm (2^L) 4 k, Nat.mul_comm (2^L) k]
  omega


variable {n p : Nat}

theorem sum_congr {f g : Nat → Nat} (n : Nat) (same : ∀ i, i<n → f i=g i) :
    rankSum f n=rankSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rankSum,rankSum,ih (fun i hi => same i (by omega)),same n (by omega)]

theorem sum_coverage {w f g : Nat → Nat} (n : Nat) (covered : ∀ i, i<n → w i ≤ f i+g i) :
    rankSum w n ≤ rankSum f n+rankSum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (fun i hi => covered i (by omega))
    have := covered n (by omega)
    simp only [rankSum]; omega

def Supported (c : Board n 4) (P Q : Fin 4) := ∀ i, c i=P ∨ c i=Q

noncomputable def pegTerm (L : Nat) (c : Board n 4) (P : Fin 4) (i : Nat) :=
  if h : i<n then if c ⟨i,h⟩=P then weight L i else 0 else 0

noncomputable def pile (L : Nat) (c : Board n 4) (P : Fin 4) (k : Nat) :=
  rankSum (pegTerm L c P) k

theorem pile_restrict (L : Nat) (c : Board n 4) (P : Fin 4) (b : Fin n) :
    pile L (belowBoard b c) P b.val=pile L c P b.val := by
  apply sum_congr; intro i hi; have hn : i<n := by omega
  simp [pegTerm,hi,hn,belowBoard,belowIndex]
  rfl

theorem pile_eq_of_agree (L k : Nat) {c d : Board n 4} (h : k ≤ n) (P : Fin 4)
    (same : ∀ i : Fin n, i.val<k → c i=d i) : pile L c P k=pile L d P k := by
  apply sum_congr; intro i hi; have hn : i<n := by omega
  simp [pegTerm,hn,same ⟨i,hn⟩ hi]

/-- Concrete level form of Bousch's Theorem 2.9 (Grosu, Theorem 7).
At the end of the path the queried peg and a second peg are empty. -/
def BouschDistance : Prop := ∀ (n L : Nat) (c : Board n 4) (ms : List (Move n 4)) (P Q : Fin 4),
  LegalPath c ms → P ≠ Q → (∀ i, run c ms i ≠ P ∧ run c ms i ≠ Q) →
  pile L c P n ≤ ms.length+penalty L

theorem metric_reach (metric : BouschDistance) (L : Nat) {c d : Board n 4} {l : Nat}
    (path : Reach c d l) (P Q : Fin 4) (diff : P ≠ Q) (clear : ∀ i, d i ≠ P ∧ d i ≠ Q) :
    pile L c P n ≤ l+penalty L := by
  obtain ⟨ms,legal,endpoint,len⟩ := path
  have h := metric n L c ms P Q legal diff (endpoint ▸ clear)
  omega

theorem below_path (b : Fin n) (c : Board n 4) (ms : List (Move n 4)) (legal : LegalPath c ms) :
    Reach (belowBoard b c) (belowBoard b (run c ms)) ms.length := by
  have h := project_below b c ms legal
  exact ⟨belowMoves b ms,h.1,h.2,belowMoves_length_le ..⟩

theorem charge_departure (metric : BouschDistance) (L : Nat) (b : Fin n) (c : Board n 4)
    (ms : List (Move n 4)) (legal : LegalPath c ms) (hit : Visits ms b) :
    pile L c (c b) b.val + 1 ≤ ms.length+penalty L := by
  obtain ⟨xs,dst,ys,rfl,idle⟩ := first_disk_move b ms hit
  obtain ⟨hl,hr⟩ := (legalPath_append ..).mp legal
  have same := run_stationary c b xs idle
  have move := hr.1
  have clear (i : Fin b.val) := move.2 (belowIndex b i) (show belowIndex b i < b from i.isLt)
  have cost := metric_reach metric L (below_path b c xs hl) (c b) dst (same ▸ move.1) (fun i =>
    ⟨(same ▸ (clear i).1),(clear i).2⟩)
  rw [pile_restrict] at cost
  simp only [List.length_append,List.length_cons]; omega

theorem complementary (P Q : Fin 4) (ne : P ≠ Q) :
    ∃ A B, A ≠ B ∧ A ≠ P ∧ A ≠ Q ∧ B ≠ P ∧ B ≠ Q ∧
      ∀ i : Fin 4, i ≠ P → i ≠ Q → i=A ∨ i=B := by
  let good (P Q A B : Fin 4) := A ≠ B ∧ A ≠ P ∧ A ≠ Q ∧ B ≠ P ∧ B ≠ Q ∧
      ∀ i : Fin 4, i ≠ P → i ≠ Q → i=A ∨ i=B
  have find : ∀ P Q : Fin 4, P ≠ Q → (List.finRange 4).any (fun A =>
      (List.finRange 4).any (fun B => decide (good P Q A B))) = true := by decide
  obtain ⟨A,_,h⟩ := List.any_eq_true.mp (find P Q ne)
  obtain ⟨B,_,h⟩ := List.any_eq_true.mp h
  exact ⟨A,B,of_decide_eq_true h⟩

theorem cover_piles (L : Nat) (c : Board n 4) {P Q : Fin 4} (split : Supported c P Q) :
    rankSum (weight L) n ≤ pile L c P n + pile L c Q n := by
  apply sum_coverage; intro i hi
  rcases split ⟨i,hi⟩ with h | h <;> simp [pegTerm,hi,h]

private theorem first_crossing (b : Fin n) (c : Board n 4) (ms : List (Move n 4)) (S : Fin 4 → Prop)
    (start : S (c b)) (finish : ¬S (run c ms b)) :
    ∃ xs dst ys, ms=xs++(b,dst)::ys ∧ S (run c xs b) ∧ ¬S dst := by
  classical
  induction ms generalizing c with
  | nil => exact False.elim (finish start)
  | cons m ms ih =>
    by_cases h : S (place c m.1 m.2 b)
    · obtain ⟨xs,dst,ys,eq,hs,hd⟩ := ih _ h finish
      exact ⟨m::xs,dst,ys,by simp [eq],hs,hd⟩
    · have eq : m.1=b := by
        apply Classical.byContradiction; intro ne; simp [place,Ne.symm ne,start] at h
      obtain ⟨_,dst⟩ := m
      subst b
      exact ⟨[],dst,ms,rfl,start,by simpa [place] using h⟩

/-- Grosu's Lemma 12, lower-bound direction. At the largest disk's first
crossing from one pair to the other, the two surviving piles can be
charged to disjoint intervals, once backwards and once forwards. -/
theorem disjoint_supports (metric : BouschDistance) (c : Board (n+1) 4) (ms : List (Move (n+1) 4))
    (legal : LegalPath c ms) (A B : Fin 4) (ab : A ≠ B) (initial : Supported c A B)
    (endOff : ∀ i, run c ms i ≠ A ∧ run c ms i ≠ B) : frameFour (n+3) ≤ 4*ms.length+1 := by
  let S (q : Fin 4) := decide (q=A ∨ q=B)
  have start (i) : S (c i)=true := decide_eq_true (initial i)
  have finish (i) : S (run c ms i)=false := by simp [S,(endOff i).1,(endOff i).2]
  let b := Fin.last n
  obtain ⟨xs,dst,ys,rfl,hsrc,hdst⟩ := first_crossing b c ms (fun q => S q=true)
    (start b) (by simp [finish])
  obtain ⟨hx,hy⟩ := (legalPath_append ..).mp legal
  let cut := run c xs
  let small := belowBoard b cut
  have move := hy.1
  obtain ⟨P,Q,pq,ps,pd,qs,qd,cover⟩ := complementary (cut b) dst move.1
  have support : Supported small P Q := fun i => cover _ (move.2 _ i.isLt).1 (move.2 _ i.isLt).2
  obtain ⟨L,threshold⟩ := partition_level n
  have left := (below_path b c xs hx).back
  have right := below_path b _ ys hy.2
  rw [below_place_dropped b b (Nat.lt_irrefl _) _ dst] at right
  have back (p : Fin 4) (hp : S p=false) (ne : p ≠ dst) : pile L small p n ≤ xs.length+penalty L := by
    apply metric_reach metric L left p dst ne
    intro i; have s := start (belowIndex b i)
    exact ⟨fun e => by rw [←e] at hp; simp [belowBoard,s] at hp,
      fun e => hdst (e ▸ s)⟩
  have fwd (p : Fin 4) (hp : S p=true) (ne : p ≠ cut b) : pile L small p n ≤ ys.length+penalty L := by
    apply metric_reach metric L right p (cut b) ne
    intro i
    have h := finish (belowIndex b i)
    rw [run_append] at h
    change S (run (place cut b dst) ys (belowIndex b i))=false at h
    exact ⟨fun e => by have eq : S p=false := e ▸ h; simp [eq] at hp,
      fun e => by have hh : S (cut b)=false := e ▸ h; change S (cut b)=true at hsrc; simp [hh] at hsrc⟩
  have coverCost := cover_piles L small support
  change rankSum (weight L) n ≤ pile L small P n + pile L small Q n at coverCost
  simp only [List.length_append,List.length_cons]
  have twoColor : ∀ a b x y z : Fin 4, a ≠ b → x ≠ y → x ≠ z → y ≠ z →
      ¬((x=a ∨ x=b) ↔ (y=a ∨ y=b)) ∨ ¬((x=a ∨ x=b) ↔ (z=a ∨ z=b)) := by decide
  by_cases sp : S P=true <;> by_cases sq : S Q=true
  · have no := twoColor A B P Q (cut b) ab pq ps qs
    simp only [S,decide_eq_true_eq] at sp sq hsrc
    change cut b=A ∨ cut b=B at hsrc
    simp [sp,sq,hsrc] at no
  · have h := fwd P sp ps; have h' := back Q (by simpa using sq) qd; omega
  · have h := back P (by simpa using sp) pd; have h' := fwd Q sq qs; omega
  · have no := twoColor A B P Q dst ab pq pd qd
    simp only [S,decide_eq_true_eq] at sp sq hdst
    simp [sp,sq,hdst] at no


private theorem disk_price (L n : Nat) : 4*weight L n ≤ frameFour (n+2)+3 := by
  obtain ⟨v,k,coord,slot,_⟩ := coordinates n
  rw [←coord,weight_at _ _ _ slot]
  by_cases zero : v=0
  · subst v; have : k=0 := by omega
    subst k
    have val := four_level 1 1 (by decide); change frameFour 2=3 at val
    change 4*min _ 1 ≤ frameFour 2+3; omega
  obtain ⟨u,rfl⟩ : ∃ u, v=u+1 := ⟨v-1,by omega⟩
  have value := four_level (u+1) 2 (by omega)
  rw [costFour_succ] at value
  have lower := frameFour_mono (show tri (u+1)+2 ≤ tri (u+1)+k+2 by omega)
  rw [value] at lower
  have h : 4*2^(u+1) ≤ u*2^(u+1)+2^(u+1)*2+4 := by
    cases u with
    | zero => decide
    | succ u => cases u with
      | zero => decide
      | succ v =>
        have scale (k t : Nat) (lo : 2 ≤ k) : 4*t ≤ k*t+t*2+4 := by
          have := Nat.mul_le_mul_right t lo; omega
        exact scale _ _ (by omega)
  have cap := Nat.min_le_right (2^L) (2^(u+1))
  omega

/-- There are at least two empty pegs. -/
def TwoFree (c : Board n 4) := ∃ A B : Fin 4, A ≠ B ∧ ∀ i, c i ≠ A ∧ c i ≠ B

theorem free_restrict {c : Board n 4} (free : TwoFree c) (b : Fin n) : TwoFree (belowBoard b c) := by
  obtain ⟨A,B,ne,h⟩ := free
  exact ⟨A,B,ne,fun i => h (belowIndex b i)⟩

theorem charge_empty (metric : BouschDistance) (L : Nat) {c d : Board n 4} {l : Nat}
    (path : Reach c d l) (free : TwoFree d) (P : Fin 4) (empty : ∀ i, d i ≠ P) :
    pile L c P n ≤ l+penalty L := by
  obtain ⟨A,B,ne,off⟩ := free
  by_cases e : P=A
  · exact metric_reach metric L path P B (e ▸ ne) (fun i => ⟨empty i,(off i).2⟩)
  · exact metric_reach metric L path P A e (fun i => ⟨empty i,(off i).1⟩)

theorem support_of_occupied {c : Board n 4} {P Q : Fin 4} (free : TwoFree c)
    (diff : P ≠ Q) (i j : Fin n) (ip : c i=P) (jq : c j=Q) : Supported c P Q := by
  obtain ⟨A,B,ne,off⟩ := free
  have p := off i; have q := off j; rw [ip] at p; rw [jq] at q
  have four : ∀ a b p q x : Fin 4, a ≠ b → p ≠ q → p ≠ a → p ≠ b → q ≠ a → q ≠ b →
      x ≠ a → x ≠ b → x=p ∨ x=q := by decide
  exact fun d => four A B P Q _ ne diff p.1 p.2 q.1 q.2 (off d).1 (off d).2

theorem base_view (c : Board (n+1) p) :
    withBase (belowBoard (Fin.last n) c) (c (Fin.last n))=c := by
  funext i; exact Fin.lastCases (by simp [withBase]) (fun j => by simp [withBase,belowBoard,belowIndex]; rfl) i

/-- Keep the largest disk on its first destination and interchange the
two pegs for all later moves of smaller disks. They occupy neither peg
at this cut, so the two paths meet on exactly the same board. -/
private theorem reflected_suffix (c : Board (n+1) 4) (P dst : Fin 4) (src : c (Fin.last n)=P) (move : Legal c (Fin.last n,dst))
    (ys : List (Move (n+1) 4)) (legal : LegalPath (place c (Fin.last n) dst) ys)
    (free : TwoFree (run (place c (Fin.last n) dst) ys))
    (dstEmpty : ∀ i, run (place c (Fin.last n) dst) ys i ≠ dst)
    (occupied : ∃ i, run (place c (Fin.last n) dst) ys i=P) :
    ∃ target, Reach (place c (Fin.last n) dst) target ys.length ∧ TwoFree target ∧ ∀ i, target i ≠ P := by
  let b := Fin.last n
  let v := place c b dst
  let swap := fun x : Fin 4 => if x=P then dst else if x=dst then P else x
  have distinct : P ≠ dst := src ▸ move.1
  have inv (x) : swap (swap x)=x := by
    by_cases a : x=P <;> by_cases e : x=dst <;> simp_all [swap,Ne.symm distinct]
  have inj (a b : Fin 4) (e : swap a=swap b) : a=b := by simpa only [inv] using congrArg swap e
  obtain ⟨zs,hl,he,hc⟩ := below_path b v ys legal
  obtain ⟨ts,ht,et,nt⟩ := rename_pegs swap inj _ zs hl
  have stable : swap ∘ belowBoard b v=belowBoard b v := by
    funext i
    have h := move.2 (belowIndex b i) (show belowIndex b i < b from i.isLt)
    have eq : belowBoard b v i=c (belowIndex b i) := by
      exact congrFun (below_place_dropped b b (Nat.lt_irrefl _) c dst) i
    simp only [Function.comp_apply,belowBoard] at *
    rw [src] at h
    simp [swap,eq,h.1,h.2]
  rw [stable] at ht et
  obtain ⟨ms,hm,em,nm⟩ := lift_over_base _ dst ts ht
  have vb : v b=dst := by simp [v,place]
  have initial : withBase (belowBoard b v) dst=v := vb ▸ base_view v
  rw [initial] at hm em
  rw [et,he] at em
  obtain ⟨A,B,ne,off⟩ := free
  obtain ⟨d,hd⟩ := occupied
  have op := off d; rw [hd] at op
  obtain ⟨Q,qp,qd,oq⟩ : ∃ Q : Fin 4, Q ≠ P ∧ Q ≠ dst ∧ ∀ i, run v ys i ≠ Q := by
    by_cases ad : A=dst
    · exact ⟨B,Ne.symm op.2,ad ▸ ne.symm,fun i => (off i).2⟩
    · exact ⟨A,Ne.symm op.1,ad,fun i => (off i).1⟩
  let target := withBase (swap ∘ belowBoard b (run v ys)) dst
  have clear (i) : target i ≠ P ∧ target i ≠ Q := by
    apply Fin.lastCases (motive := fun i => target i ≠ P ∧ target i ≠ Q) _ _ i
    · simpa [target,withBase] using And.intro distinct.symm qd.symm
    · intro j
      have d := dstEmpty (belowIndex b j)
      change run v ys (belowIndex b j) ≠ dst at d
      have q := oq (belowIndex b j)
      by_cases h : run v ys (belowIndex b j)=P <;>
        simp [target,withBase,Function.comp_def,belowBoard,swap,h,d,q,distinct.symm,qd.symm]
  exact ⟨target,⟨ms,hm,em,by omega⟩,⟨P,Q,Ne.symm qp,clear⟩,fun i => (clear i).1⟩


theorem pile_last (L : Nat) (c : Board (n+1) 4) (P : Fin 4) :
    pile L c P (n+1) = pile L (belowBoard (Fin.last n) c) P n +
      (if c (Fin.last n)=P then weight L n else 0) := by
  rw [show pile L (belowBoard (Fin.last n) c) P n = pile L c P n from pile_restrict ..]
  unfold pile; rw [rankSum]; simp [pegTerm]; rfl

/-- A common form of Grosu's Lemmas 13 and 14. The starting board is
arbitrary. Every disk initially on the queried peg must move, and the
ending board must have two empty pegs. -/
theorem charge_to_two_free (metric : BouschDistance) (L : Nat) (c : Board n 4)
    (ms : List (Move n 4)) (legal : LegalPath c ms) (free : TwoFree (run c ms)) (P : Fin 4)
    (hits : ∀ i, c i=P → Visits ms i) : pile L c P n ≤ ms.length+penalty L := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let b := Fin.last n
    let small := belowBoard b c
    by_cases top : c b=P
    · by_cases empty : ∀ i, run c ms i ≠ P
      · exact charge_empty metric L ⟨ms,legal,rfl,Nat.le_refl _⟩ free P empty
      obtain ⟨i,oi⟩ := Classical.not_forall.mp empty
      have occupied : run c ms i=P := Classical.not_not.mp oi
      obtain ⟨xs,dst,ys,rfl,idle⟩ := first_disk_move b ms (hits b top)
      obtain ⟨hl,hr⟩ := (legalPath_append ..).mp legal
      let cut := run c xs
      let v := place cut b dst
      have same : cut b=P := (run_stationary c b xs idle).trans top
      have distinct : P ≠ dst := same ▸ hr.1.1
      rw [run_append] at free occupied
      change TwoFree (run v ys) at free
      change run v ys i=P at occupied
      by_cases noDst : ∀ i, run v ys i ≠ dst
      · obtain ⟨target,tail,tf,clear⟩ := reflected_suffix cut P dst same hr.1 ys hr.2 free noDst ⟨i,occupied⟩
        have front : Reach c v (xs.length+1) :=
          ⟨xs++[(b,dst)],(legalPath_append ..).mpr ⟨hl,hr.1,trivial⟩,run_append ..,by simp⟩
        have cost := charge_empty metric L (front.trans tail) tf P clear
        simp only [List.length_append,List.length_cons]; omega
      · obtain ⟨j,oj⟩ := Classical.not_forall.mp noDst
        have support := support_of_occupied free distinct i j occupied (Classical.not_not.mp oj)
        have clear (d : Fin b.val) := hr.1.2 (belowIndex b d) (show belowIndex b d < b from d.isLt)
        have off (d : Fin b.val) : belowBoard b cut d ≠ P ∧ belowBoard b cut d ≠ dst :=
          ⟨same ▸ (clear d).1,(clear d).2⟩
        have pre := metric_reach metric L (below_path b c xs hl) P dst distinct off
        have tail := (below_path b v ys hr.2).back
        have ve : belowBoard b v=belowBoard b cut := below_place_dropped b b (Nat.lt_irrefl _) _ _
        rw [ve] at tail
        have extra : weight L n ≤ ys.length+1 := by
          cases n with
          | zero => have h := weight_at L 0 0 (by decide); change weight L 0 = min _ 1 at h; omega
          | succ k =>
            obtain ⟨zs,hz,ez,len⟩ := tail
            have estimate := disjoint_supports metric _ zs hz P dst distinct
              (fun d => support (belowIndex b d)) (ez ▸ off)
            have price := disk_price L (k+1)
            change frameFour (k+3) ≤ _ at estimate
            change 4*weight L (k+1) ≤ frameFour (k+3)+3 at price
            omega
        rw [pile_last,ite_eq_left top]
        change pile L (belowBoard (Fin.last n) c) P n ≤ _ at pre
        simp only [List.length_append,List.length_cons]; omega
    · obtain ⟨hz,ez⟩ := project_below b c ms legal
      have sub := ih (belowBoard b c) (belowMoves b ms) hz (ez ▸ free_restrict free b)
        (fun i h => below_retains_visit (b := b) i (hits (belowIndex b i) h))
      have cost := belowMoves_length_le b ms
      rw [pile_last,ite_eq_right top,Nat.add_zero]
      exact Nat.le_trans sub (Nat.add_le_add_right cost _)


/-- The single-pile specialization (Grosu, Lemma 8) gives the full
four-peg tower lower bound by applying the distance estimate to a
short evacuation obtained from any alleged short transfer. -/
theorem four_tower_of_bousch (metric : BouschDistance) (n : Nat) : TowerLowerBound n 4 (frameFour n) := by
  cases n with
  | zero =>
    have val := four_level 0 0 (by decide); change frameFour 0=0 at val
    intro _ _ _ _ _ _; rw [val]; exact Nat.zero_le _
  | succ n =>
    apply Classical.byContradiction; intro bad
    obtain ⟨A,B,ms,ne,path,short⟩ := short_evacuation_of_tower_failure bad
    obtain ⟨v,k,eq,slot,_⟩ := coordinates n
    have get (L : Nat) : rankSum (weight L) n ≤ ms.length+penalty L := by
      have bound := metric n L (fun _ => A) ms A B path.legal ne path.evacuated
      have sum : rankSum (weight L) n=pile L (fun _ : Fin n => A) A n :=
        sum_congr n (fun i hi => by simp [pegTerm,hi])
      exact sum ▸ bound
    have val := four_level v (k+1) (by omega)
    rw [←Nat.add_assoc,eq] at val
    cases v with
    | zero =>
      have z : k=0 := by omega
      subst k; change 0=n at eq
      subst n; change frameFour 1=1 at val; change 2*ms.length+1 < frameFour 1 at short; omega
    | succ L =>
      rw [costFour_succ] at val
      rw [tri_succ] at eq
      have coord : tri L+(L+1+k)=n := by omega
      have bound := get L
      conv at bound => lhs; rw [←coord,mass_tail]
      rw [Nat.pow_succ,Nat.mul_add,Nat.mul_one] at val
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at bound
      rw [←Nat.mul_assoc L, Nat.mul_right_comm (2^L) 2 k,Nat.mul_comm (2^L) k] at val
      omega

end Hanoi.Grosu

end ModHanoiBousch

section ModHanoiGrosuFour

/-! Four-peg essential paths, using Bousch's two-empty-peg theorem. -/
namespace Hanoi.Grosu
open Essential FrameLevels IntervalBound
variable {n : Nat}

private def Sweeps (c : Board n 4) (P : Fin 4) (ms : List (Move n 4)) :=
  ∀ i, c i=P → Visits ms i

private theorem missed {c : Board n 4} {P : Fin 4} {ms : List (Move n 4)} (h : ¬Sweeps c P ms) :
    ∃ i, c i=P ∧ ¬Visits ms i := by
  obtain ⟨i,no⟩ := Classical.not_forall.mp h
  by_cases onPeg : c i=P
  · exact ⟨i,onPeg,fun m => no (fun _ => m)⟩
  · exact False.elim (no (fun h => False.elim (onPeg h)))

/-- At a cut the two directions together visit every disk. If one disk
on P stays fixed in one direction, no larger disk on P moves there.
Consequently one direction sweeps the entire pile on P. -/
private theorem sweeps_side (c : Board n 4) (P : Fin 4) (xs ys : List (Move n 4))
    (lx : LegalPath c xs) (ly : LegalPath c ys) (vis : ∀ i, Visits xs i ∨ Visits ys i) :
    Sweeps c P xs ∨ Sweeps c P ys := by
  apply Classical.or_iff_not_imp_left.mpr
  intro nx
  apply Classical.byContradiction; intro ny
  obtain ⟨i,ip,fi⟩ := missed nx
  obtain ⟨j,jp,fj⟩ := missed ny
  have ix := (vis i).resolve_left fi
  have jy := (vis j).resolve_right fj
  by_cases lt : i<j
  · exact (barrier i j lt c xs lx fi).1 (jp.trans ip.symm) jy
  by_cases gt : j<i
  · exact (barrier j i gt c ys ly fj).1 (ip.trans jp.symm) ix
  have eq : i=j := by omega
  exact fj (eq ▸ ix)

/-- Reverse the part preceding a distinguished move and erase the largest
disk on both sides. The outward paths start on the same smaller board. -/
private theorem cut_paths
    (c : Board (n+1) 4) (xs ys : List (Move (n+1) 4)) (dst : Fin 4)
    (legal : LegalPath c (xs++((Fin.last n),dst)::ys)) (all : ∀ d, Visits (xs++((Fin.last n),dst)::ys) d) :
    let start := belowBoard (Fin.last n) (run c xs)
    ∃ left right, LegalPath start left ∧ LegalPath start right ∧ left.length ≤ xs.length ∧
      right.length ≤ ys.length ∧ run start left=belowBoard (Fin.last n) c ∧
      run start right=belowBoard (Fin.last n) (run c (xs++((Fin.last n),dst)::ys)) ∧
      ∀ i, Visits left i ∨ Visits right i := by
  let b := Fin.last n
  have ⟨lx,ly⟩ := (legalPath_append ..).mp legal
  obtain ⟨hx,ex⟩ := project_below b c xs lx
  obtain ⟨hy,ey⟩ := project_below b _ ys ly.2
  rw [below_place_dropped b b (Nat.lt_irrefl _) _ dst] at hy ey
  obtain ⟨back,hb,endBack,len,hits⟩ := path_backwards_with_visits _ _ hx
  rw [ex] at hb endBack
  refine ⟨back,belowMoves b ys,hb,hy,len ▸ belowMoves_length_le b xs,belowMoves_length_le ..,endBack,?_,?_⟩
  · simpa only [run_append,run] using ey
  · intro i
    obtain ⟨m,hm,e⟩ := all (belowIndex b i)
    rcases List.mem_append.mp hm with h | h
    · exact Or.inl (hits i (below_retains_visit (b := b) i ⟨m,h,e⟩))
    · rcases List.mem_cons.mp h with rfl | h
      · exact False.elim (Fin.ne_of_lt (show belowIndex b i < b from i.isLt) e.symm)
      · exact Or.inr (below_retains_visit (b := b) i ⟨m,h,e⟩)

private theorem fixed_at_end (c : Board n 4) (ms : List (Move n 4)) (d : Fin n) (fixed : ¬Visits ms d) :
    run c ms d=c d := run_stationary c d ms (fun m h e => fixed ⟨m,h,e⟩)

/-- From a largest-disk move, a path ending on at most two pegs must
sweep one of the two smaller piles. Otherwise two stationary disks keep
the largest one on a third peg throughout. -/
private theorem one_pile_swept (c : Board (n+1) 4) (ms : List (Move (n+1) 4))
    (legal : LegalPath c ms) (free : TwoFree (run c ms)) (P Q : Fin 4) (pq : P ≠ Q)
    (bp : c (Fin.last n) ≠ P) (bq : c (Fin.last n) ≠ Q) :
    Sweeps c P ms ∨ Sweeps c Q ms := by
  by_cases both : Sweeps c P ms
  · exact Or.inl both
  right; apply Classical.byContradiction; intro no
  obtain ⟨i,ip,fi⟩ := missed both
  obtain ⟨j,jq,fj⟩ := missed no
  let b := Fin.last n
  have ib : i < b := by
    have ne : i ≠ b := fun e => bp ((congrArg c e).symm.trans ip)
    have le : i ≤ b := Fin.le_last _; omega
  have jb : j < b := by
    have ne : j ≠ b := fun e => bq ((congrArg c e).symm.trans jq)
    have le : j ≤ b := Fin.le_last _; omega
  have ci := (fixed_at_end c ms i fi).trans ip
  have cj := (fixed_at_end c ms j fj).trans jq
  have support := support_of_occupied free pq i j ci cj b
  have locked (s : Fin (n+1)) (sb : s<b) (fixed : ¬Visits ms s) (off : c b ≠ c s) :=
    ((barrier s b sb c ms legal fixed).2 off).finish
  have p := locked i ib fi (ip ▸ bp)
  have q := locked j jb fj (jq ▸ bq)
  exact support.elim (ip ▸ p) (jq ▸ q)


private theorem arm_charge (metric : BouschDistance) (L : Nat) (c : Board (n+1) 4)
    (ms : List (Move (n+1) 4)) (legal : LegalPath c ms) (free : TwoFree (run c ms))
    (P Q : Fin 4) (pq : P ≠ Q) (bp : c (Fin.last n) ≠ P) (bq : c (Fin.last n) ≠ Q) :
    pile L (belowBoard (Fin.last n) c) P n ≤ ms.length+penalty L ∨
    pile L (belowBoard (Fin.last n) c) Q n ≤ ms.length+penalty L := by
  let b := Fin.last n
  have get (R : Fin 4) (sweep : Sweeps c R ms) :
      pile L (belowBoard b c) R n ≤ ms.length+penalty L := by
    obtain ⟨hl,eq⟩ := project_below b c ms legal
    have charge := charge_to_two_free metric L (belowBoard b c) (belowMoves b ms) hl
      (eq ▸ free_restrict free b) R (fun i h => below_retains_visit (b := b) i (sweep _ h))
    exact Nat.le_trans charge (Nat.add_le_add_right (belowMoves_length_le ..) _)
  exact (one_pile_swept c ms legal free P Q pq bp bq).imp (get P) (get Q)

/-- Lower bound in Grosu's Lemma 16, also valid when both endpoints
use the same pair. The two piles at a largest-disk move can be assigned
one to each half: every pile is swept on some side, and every side
sweeps some pile. The weight is charged separately on the assigned sides. -/
theorem two_free_essential (metric : BouschDistance) (c : Board (n+1) 4)
    (ms : List (Move (n+1) 4)) (legal : LegalPath c ms) (all : ∀ d, Visits ms d)
    (start : TwoFree c) (finish : TwoFree (run c ms)) : frameFour (n+3) ≤ 4*ms.length+1 := by
  let b := Fin.last n
  obtain ⟨xs,dst,ys,rfl,_⟩ := first_disk_move b ms (all b)
  obtain ⟨hx,hy⟩ := (legalPath_append ..).mp legal
  let cut := run c xs
  let small := belowBoard b cut
  obtain ⟨P,Q,pq,ps,pd,qs,qd,cover⟩ := complementary (cut b) dst hy.1.1
  have split : Supported small P Q := fun i => cover _ (hy.1.2 _ i.isLt).1 (hy.1.2 _ i.isLt).2
  obtain ⟨L,threshold⟩ := partition_level n
  have total := cover_piles L small split
  change rankSum (weight L) n ≤ pile L small P n+pile L small Q n at total
  obtain ⟨back,hb,eb,lb,_⟩ := path_backwards_with_visits c xs hx
  have left := arm_charge metric L cut back hb (eb ▸ start) P Q pq ps.symm qs.symm
  rw [lb] at left
  have right := arm_charge metric L (place cut b dst) ys hy.2
    (by simpa only [run_append,run] using finish) P Q pq (by simpa [place,b] using pd.symm)
    (by simpa [place,b] using qd.symm)
  rw [below_place_dropped b b (Nat.lt_irrefl _) cut dst] at right
  obtain ⟨lx,ry,hl,hr,nl,nr,el,er,vis⟩ := cut_paths c xs ys dst legal all
  have either (R : Fin 4) : pile L small R n ≤ xs.length+penalty L ∨ pile L small R n ≤ ys.length+penalty L := by
    rcases sweeps_side small R lx ry hl hr vis with sw | sw
    · exact Or.inl (Nat.le_trans (charge_to_two_free metric L _ _ hl (el ▸ free_restrict start b) _ sw)
        (Nat.add_le_add_right nl _))
    · exact Or.inr (Nat.le_trans (charge_to_two_free metric L _ _ hr (er ▸ free_restrict finish b) _ sw)
        (Nat.add_le_add_right nr _))
  have fp := either P
  have fq := either Q
  change pile L small P n ≤ _ ∨ pile L small Q n ≤ _ at left right
  simp only [List.length_append,List.length_cons]; omega


private theorem pile_above (L : Nat) (c : Board n 4) (P : Fin 4) (d : Fin n) (k : Nat)
    (dk : d.val<k) (kn : k ≤ n) (bottom : ∀ i : Fin n, i.val<k → c i=P → i ≤ d) :
    pile L c P k ≤ pile L c P d.val + weight L d.val := by
  induction k with
  | zero => omega
  | succ k ih =>
    have eq : pile L c P (k+1)=pile L c P k + pegTerm L c P k := rfl
    rw [eq]
    by_cases same : k=d.val
    · subst k; simp [pegTerm,d.isLt]; split <;> omega
    · have h := ih (by omega) (by omega) (fun i hi => bottom i (by omega))
      have hk : k<n := by omega
      have no : c ⟨k,hk⟩ ≠ P := by
        intro e; have le := bottom ⟨k,hk⟩ (show k<k+1 by omega) e
        change k ≤ d.val at le; omega
      simp only [pegTerm,dite_eq_left hk,ite_eq_right no,Nat.add_zero]; exact h

/-- Of the first u+1 ranks only the bottom of the Q pile is omitted.
Its weight is at most that of rank u. -/
private theorem cover_except_bottom (L u : Nat) (c : Board (u+2) 4) (P Q : Fin 4) (d : Fin (u+2))
    (ds : d.val<u+1) (split : ∀ i : Fin (u+2), i.val<u+1 → c i=P ∨ c i=Q)
    (bottom : ∀ i : Fin (u+2), i.val<u+1 → c i=Q → i ≤ d) :
    rankSum (weight L) u ≤ pile L c P (u+1)+pile L c Q d.val := by
  have cover : rankSum (weight L) (u+1) ≤ pile L c P (u+1)+pile L c Q (u+1) := by
    apply sum_coverage; intro i hi
    have hn : i<u+2 := by omega
    rcases split ⟨i,hn⟩ hi with h | h <;> simp [pegTerm,hn,h]
  have cut := pile_above L c Q d (u+1) ds (by omega) bottom
  have mono := weight_mono L (show d.val ≤ u by omega)
  rw [rankSum] at cover; omega

private theorem free_of_support {c : Board n 4} {P Q : Fin 4} (pq : P ≠ Q) (h : Supported c P Q) : TwoFree c := by
  obtain ⟨A,B,ab,ap,aq,bp,bq,_⟩ := complementary P Q pq
  exact ⟨A,B,ab,fun i => by rcases h i with e | e; exact e ▸ ⟨Ne.symm ap,Ne.symm bp⟩; exact e ▸ ⟨Ne.symm aq,Ne.symm bq⟩⟩

theorem pick_bottom {p : Nat} (c : Board n p) (Q : Fin p) (occ : ∃ i, c i=Q) :
    ∃ d, c d=Q ∧ ∀ i, c i=Q → i ≤ d := by
  obtain ⟨i,hi⟩ := occ
  obtain ⟨_,⟨d,hd,rfl⟩,least⟩ := least_witness (A := fun t => ∃ d : Fin n, c d=Q ∧ n-d.val=t)
    ⟨_,i,hi,rfl⟩
  refine ⟨d,hd,fun j hj => ?_⟩
  have := least _ ⟨j,hj,rfl⟩; omega

/-- Start the two paths at the split board, with the second-largest disk
moving on the first path. The other bottom moves on the opposite path,
before that departure, or after it. Only the middle case needs the
essential-path bound between two boards with two free pegs. -/
private theorem oriented_fork (metric : BouschDistance) (u : Nat) (c : Board (u+2) 4)
    (P Q : Fin 4) (pq : P ≠ Q) (support : Supported c P Q)
    (s : Fin (u+2)) (largest : s=Fin.last (u+1)) (sp : c s=P)
    (d : Fin (u+2)) (dq : c d=Q) (bottom : ∀ i, c i=Q → i ≤ d)
    (xs ys : List (Move (u+2) 4)) (lx : LegalPath c xs) (ly : LegalPath c ys)
    (sx : Visits xs s) (dxy : Visits xs d ∨ Visits ys d) :
    frameFour (u+3)+3 ≤ 4*(xs.length+ys.length) := by
  subst s
  let s := Fin.last (u+1)
  have ds : d<s := by
    have ne : d ≠ s := fun eq => pq (sp.symm.trans ((congrArg c eq).symm.trans dq))
    have le : d ≤ s := Fin.le_last _; omega
  obtain ⟨L,threshold⟩ := partition_level u
  by_cases after : Visits ys d
  · have cover := cover_except_bottom L u c P Q d ds (fun i _ => support i) (fun i _ => bottom i)
    have left := charge_departure metric L s c xs lx sx
    have right := charge_departure metric L d c ys ly after
    change pile L c (c s) (u+1)+1 ≤ _ at left
    rw [sp] at left; rw [dq] at right; omega
  obtain ⟨pre,dst,post,rfl,idle⟩ := first_disk_move s xs sx
  have ⟨hl,hr⟩ := (legalPath_append ..).mp lx
  let cut := run c pre
  let next := place cut s dst
  have still : cut s=P := (run_stationary c s pre idle).trans sp
  have pd : P ≠ dst := still ▸ hr.1.1
  have clear (i : Fin s.val) : belowBoard s cut i ≠ P ∧ belowBoard s cut i ≠ dst := by
    have h := hr.1.2 (belowIndex s i) (show belowIndex s i < s from i.isLt)
    exact ⟨still ▸ h.1,h.2⟩
  by_cases early : Visits pre d
  · obtain ⟨hz,ez⟩ := project_below s c pre hl
    have visits (i : Fin s.val) : Visits (belowMoves s pre) i := by
      apply below_retains_visit (b := s)
      let j := belowIndex s i
      apply Classical.byContradiction; intro fixed
      rcases support j with jp | jq
      · have e := (fixed_at_end c pre j fixed).trans jp; exact (clear i).1 e
      · have le := bottom j jq
        by_cases eq : j=d
        · exact fixed (show Visits pre j from eq ▸ early)
        · have lt : j<d := by omega
          exact (barrier j d lt c pre hl fixed).1 (dq.trans jq.symm) early
    have sf := free_of_support pq (show Supported (belowBoard s c) P Q from fun i => support _)
    have ef : TwoFree (run (belowBoard s c) (belowMoves s pre)) := ez ▸ ⟨P,dst,pd,clear⟩
    have cost := two_free_essential (n := u) metric _ _ hz visits sf ef
    have size := belowMoves_length_le s pre
    simp only [List.length_append,List.length_cons]; omega
  · have fixed : cut d=Q := (fixed_at_end c pre d early).trans dq
    have qdst : Q ≠ dst := fixed ▸ (hr.1.2 d ds).2
    have later : Visits post d := by
      obtain ⟨m,hm,e⟩ := dxy.resolve_right after
      rcases List.mem_append.mp hm with h | h
      · exact False.elim (early ⟨m,h,e⟩)
      rcases List.mem_cons.mp h with rfl | h
      · exact False.elim (Fin.ne_of_lt ds e.symm)
      · exact ⟨m,h,e⟩
    obtain ⟨A,B,ab,ap,ad,bp,bd,free⟩ := complementary P dst pd
    obtain ⟨R,rp,rd,rq,split⟩ : ∃ R : Fin 4, R ≠ P ∧ R ≠ dst ∧ R ≠ Q ∧
        ∀ i : Fin (u+2), i.val<u+1 → cut i=R ∨ cut i=Q := by
      have side := free Q pq.symm qdst
      have pair (i : Fin (u+2)) (h : i.val<u+1) := free (cut i) (still ▸ (hr.1.2 i h).1) (hr.1.2 i h).2
      rcases side with rfl | rfl
      · exact ⟨B,bp,bd,ab.symm,fun i h => (pair i h).symm⟩
      · exact ⟨A,ap,ad,ab,pair⟩
    have staysBottom (i : Fin (u+2)) (_ : i.val<u+1) (atQ : cut i=Q) : i ≤ d := by
      apply Nat.le_of_not_gt; intro gt
      have off : c i ≠ c d := by intro e; have := bottom i (e.trans dq); omega
      exact ((barrier d i gt c pre hl early).2 off).finish (atQ.trans dq.symm)
    have cover := cover_except_bottom L u cut R Q d ds split staysBottom
    have left := metric_reach metric L (below_path s c pre hl).back R dst rd (fun i => by
      rcases support (belowIndex s i) with e | e
      · exact ⟨fun h => rp (h.symm.trans e),fun h => pd (e.symm.trans h)⟩
      · exact ⟨fun h => rq (h.symm.trans e),fun h => qdst (e.symm.trans h)⟩)
    rw [pile_restrict] at left
    change pile L cut R (u+1) ≤ _ at left
    have right := charge_departure metric L d next post hr.2 later
    have nd : next d=Q := by simpa [next,place,Fin.ne_of_lt ds] using fixed
    rw [nd] at right
    have equal : pile L next Q d.val=pile L cut Q d.val := by
      apply pile_eq_of_agree L _ (Nat.le_of_lt d.isLt) Q
      intro i hi; have ne : i ≠ s := fun eq => by subst i; omega
      simp [next,place,ne]
    rw [equal] at right
    simp only [List.length_append,List.length_cons]; omega

/-- Grosu's four-peg essential lower bound, from Bousch's distance theorem
alone. The cut and both outgoing paths are extracted from the input path. -/
theorem four_essential_of_bousch (metric : BouschDistance) (y : Nat) (lo : 3 ≤ y) :
    EssentialLowerBound y 4 ((frameFour y+7)/4) := by
  apply four_essential_of_two_stacks (four_tower_of_bousch metric) _ y lo
  intro k big
  obtain ⟨u,rfl⟩ : ∃ u, k=u+1 := ⟨k-1,by omega⟩
  intro c ms legal all two
  let b := Fin.last (u+2)
  obtain ⟨xs,dst,ys,eq,_⟩ := first_disk_move b ms (all b)
  subst ms
  let cut := run c xs
  let small := belowBoard b cut
  let s := Fin.last (u+1)
  have move := ((legalPath_append c xs ((b,dst)::ys)).mp legal).2.1
  obtain ⟨A,B,ab,_,_,_,_,cover⟩ := complementary (cut b) dst move.1
  have pair : Supported small A B := fun i => cover _ (move.2 _ i.isLt).1 (move.2 _ i.isLt).2
  obtain ⟨P,Q,pq,split,sp⟩ : ∃ P Q : Fin 4, P ≠ Q ∧ Supported small P Q ∧ small s=P := by
    rcases pair s with e | e
    · exact ⟨A,B,ab,pair,e⟩
    · exact ⟨B,A,ab.symm,fun i => (pair i).symm,e⟩
  have used : ∃ i, small i=Q := by
    apply Classical.byContradiction; intro none
    apply two xs dst ys rfl P
    funext i; exact (split i).resolve_right (fun e => none ⟨i,e⟩)
  obtain ⟨d,dq,bottom⟩ := pick_bottom small Q used
  obtain ⟨left,right,hl,hr,nl,nr,_,_,hits⟩ := cut_paths c xs ys dst legal all
  have cost : frameFour (u+3)+3 ≤ 4*(left.length+right.length) := by
    rcases hits s with onLeft | onRight
    · exact oriented_fork metric u small P Q pq split s rfl sp d dq bottom left right hl hr onLeft (hits d)
    · rw [Nat.add_comm left.length right.length]
      exact oriented_fork metric u small P Q pq split s rfl sp d dq bottom right left hr hl onRight (hits d).symm
  change (frameFour (u+3)+7)/4 ≤ _
  simp only [List.length_append,List.length_cons]; omega


/-- All tetrahedral five-peg seeds needed at the original cutoff. -/
theorem five_tetrahedral_of_bousch (metric : BouschDistance) (w : Nat) (large : 7 ≤ w) :
    EssentialLowerBound (tet w) 5 ((w-1)*2^(w-6)) :=
  five_tetrahedral (four_essential_of_bousch metric) w large

end Hanoi.Grosu

end ModHanoiGrosuFour
