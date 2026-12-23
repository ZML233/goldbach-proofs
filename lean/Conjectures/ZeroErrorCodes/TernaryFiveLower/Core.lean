import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.ClearExcept

/-
移植自 Ada Folio (Pan Arabica Systems) 在 leaps-in-bounds 的数学证书。
原始来源：https://github.com/daniel-munro/leaps-in-bounds/pull/342
上游提交：2e82f63600246a2774522801c9978c3aa06b6fe6
数理依据：Kamps 与 van Lint (1967)；Östergård 与 Weakley (2002) 第 2 节。
保留原证书的归属；此版本适配冻结命题和平台的核验规则。

MIT License

Copyright (c) 2025 Daniel Munro

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace TernaryFiveCertificate

/-- Open Hamming neighborhood for a word written as a base-three numeral. -/
def adj (m x : Nat) : List Nat :=
  (List.range (3^m)).filter fun y =>
    ((List.range m).filter fun k => x / 3^k % 3 != y / 3^k % 3).length == 1

end TernaryFiveCertificate

/-!
# A finite initial segment-count proof for the five-match football pool

Kamps and van Lint proved the value 27 in 1967. This module formalizes a
computational route from the initial segment inequalities in §2 of Östergård and
Weakley (2002), applied to 26 tickets. Their published orbit counts concern
27 tickets; the finite tables below concern 26.

Write `a[i]` for the number of tickets in a initial segment and `s[i]` for those that
also predict a fixed next symbol. In the child ball inequality, the other
two new symbols contribute `a[i] - s[i]` tickets. This gives a lower bound
on `score m i s`. Applying the lower bound to the other symbols also gives an
upper bound, since the three slices add to `a`.

`solveSlice_complete` proves the search retains each actual slice. Taking
all ordered triples that add to their parent therefore retains each full
extension. `relabel` checks every use of symmetry against Hamming adjacency
and lifts the relabeling to all remaining digits. The nine surviving
three-coordinate types have no fourth-coordinate symbol slice. For each
terminal type, the proof splits on a few integer entries and adds explicit
nonnegative multiples of the slice inequalities. All 25 leaves give a
contradictory inequality. Variable
orders, type representatives, and permutations below come from a separate search and are
generated hints; the kernel checks the enumerations and all relabelings.
-/


namespace TernaryFiveCertificate


def dot (xs : List Nat) (f : Nat → Nat) := (xs.map f).sum

theorem dot_mono {xs : List Nat} {f g : Nat → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : dot xs f ≤ dot xs g := by
  induction xs with
  | nil => simp [dot]
  | cons a as ih =>
    simp only [dot, List.map_cons, List.sum_cons] at *
    exact Nat.add_le_add (h _ (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem dot_add (xs : List Nat) (f g : Nat → Nat) :
    dot xs (fun x => f x + g x) = dot xs f + dot xs g := by
  induction xs with
  | nil => simp [dot]
  | cons a as ih => simp [dot] at *; omega

structure PrefixConstraints (q : Nat → Nat → Nat) (m : Nat) : Prop where
  split : ∀ k : Nat, m ≤ k → k < 4 → ∀ i < 3^k, q k i =
    q (k+1) (3*i) + q (k+1) (3*i+1) + q (k+1) (3*i+2)
  cap : ∀ k : Nat, m ≤ k → k ≤ 4 → ∀ i < 3^k, q k i ≤ 3^(5-k)
  cover : ∀ k : Nat, m ≤ k → k ≤ 4 → ∀ i < 3^k, 3^(5-k) ≤
    (11-2*k)*q k i + dot (adj k i) (q k)

def Possible (m : Nat) (a : List Nat) : Prop :=
  ∃ q, PrefixConstraints q m ∧ ∀ i < 3^m, q m i = a[i]?.getD 0

theorem adj_lt {m i y : Nat} (h : y ∈ adj m i) : y < 3^m := by
  exact List.mem_range.mp (List.mem_filter.mp h).1

def digits (k : Nat) := List.range (3^k)

-- A child of a initial segment has two neighbors sharing its parent. All its other
-- neighbors retain its new symbol and change one earlier coordinate.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem adjacent_child {m i j : Nat} (hm : m < 4) (hi : i < 3^m) (hj : j < 3) :
    ((adj (m+1) (3*i+j)).Perm
      (((adj m i).map fun y => 3*y+j) ++
       (((List.range 3).filter fun l => l != j).map fun l => 3*i+l))) := by
  have e : ∀ m : Fin 4, ∀ i : Fin (3^m.val), ∀ j : Fin 3,
      ((adj (m.val+1) (3*i.val+j.val)).Perm
      (((adj m.val i.val).map fun y => 3*y+j.val) ++
       (((List.range 3).filter fun l => l != j.val).map fun l => 3*i.val+l))) := by decide +kernel
  exact e ⟨m,hm⟩ ⟨i,hi⟩ ⟨j,hj⟩

def weight (m : Nat) := 8-2*m

def score (m i : Nat) (f : Nat → Nat) :=
  weight m * f i + dot (adj m i) f

theorem score_add (m i : Nat) (f g : Nat → Nat) :
    score m i (fun x => f x + g x) = score m i f + score m i g := by
  simp only [score, Nat.mul_add, dot_add]; omega

theorem sliceLower (m : Nat) (hm : m < 4) (q : Nat → Nat → Nat)
    (hs : PrefixConstraints q m) (j : Nat) (hj : j < 3) (i : Nat) (hi : i < 3^m) :
    3^(4-m) ≤ q m i + score m i (fun y => q (m+1) (3*y+j)) := by
  have hx : 3*i+j < 3^(m+1) := by rw [Nat.pow_succ]; omega
  have hl := hs.cover (m+1) (by omega) (by omega) (3*i+j) hx
  have hr := hs.split m (by omega) hm i hi
  have hp := ((adjacent_child hm hi hj).map (q (m+1))).sum_eq
  simp only [List.map_append,List.sum_append,List.map_map] at hp
  change _ ≤ _ + ((adj _ _).map _).sum at hl
  rw [hp] at hl
  have e : 11-2*(m+1) = weight m + 1 := by unfold weight; omega
  rw [e, Nat.add_mul, one_mul] at hl
  unfold score dot
  change _ ≤ _ + ((weight m * _) + (((adj m i).map (fun y => q (m+1) (3*y+j))).sum))
  have ex : 5-(m+1) = 4-m := by omega
  rw [ex] at hl
  have jj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases jj with rfl | rfl | rfl <;>
    simp [List.range_succ,Function.comp_def] at hl ⊢ <;> omega

def ar (a : List Nat) (i : Nat) := a[i]?.getD 0

def Admissible (m : Nat) (a : List Nat) (s : Nat → Nat) :=
  (∀ i < 3^m, s i ≤ min (ar a i) (3^(4-m))) ∧ (∀ i < 3^m,
   3^(4-m) ≤ ar a i + score m i s ∧
   score m i s + 2*3^(4-m) ≤ score m i (ar a) + 2*ar a i)

theorem sliceOK (m : Nat) (hm : m < 4) (q : Nat → Nat → Nat)
    (hs : PrefixConstraints q m) (a : List Nat) (ha : ∀ i < 3^m, q m i = ar a i)
    (j : Nat) (hj : j < 3) : Admissible m a (fun i => q (m+1) (3*i+j)) := by
  let f := fun (j i : Nat) => q (m+1) (3*i+j)
  have hjj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have split : ∀ x < 3^m, f 0 x + f 1 x + f 2 x = ar a x := by
    intro x hx; simpa [f, ← ha x hx] using (hs.split m (by omega) hm x hx).symm
  constructor
  · intro i hi
    apply Nat.le_min.mpr; constructor
    · have := split i hi
      rcases hjj with rfl | rfl | rfl <;> simp [f] at * <;> omega
    · have hx : 3*i+j < 3^(m+1) := by rw [Nat.pow_succ]; omega
      have hc := hs.cap (m+1) (by omega) (by omega) _ hx
      simpa only [show 5-(m+1) = 4-m by omega] using hc
  · intro i hi
    have lower (l : Nat) (hl : l < 3) : 3^(4-m) ≤ ar a i + score m i (f l) := by
      rw [← ha i hi]; exact sliceLower m hm q hs l hl i hi
    refine ⟨lower j hj, ?_⟩
    have add : score m i (f 0) + score m i (f 1) + score m i (f 2) = score m i (ar a) := by
      rw [← score_add, ← score_add]
      unfold score
      dsimp only
      rw [show (f 0 i + f 1 i + f 2 i) = ar a i from split i hi]
      congr 1
      apply Nat.le_antisymm
      · apply dot_mono; intro x hx; have e := split x (adj_lt hx); omega
      · apply dot_mono; intro x hx; have e := split x (adj_lt hx); omega
    have h0 := lower 0 (by decide)
    have h1 := lower 1 (by decide)
    have h2 := lower 2 (by decide)
    change score m i (f j) + _ ≤ _
    rcases hjj with rfl | rfl | rfl <;> omega


-- Interval propagation in a single symbol slice. Either extremal score
-- can disqualify a box before its remaining variables are fixed.
def goodBox (m : Nat) (a : List Nat) (lo hi : Nat → Nat) : Bool :=
  (digits m).all fun i =>
    3^(4-m) ≤ ar a i + score m i hi &&
    score m i lo + 2*3^(4-m) ≤ score m i (ar a) + 2*ar a i

theorem score_mono {m i : Nat} (hi : i < 3^m) {f g : Nat → Nat}
    (h : ∀ j < 3^m, f j ≤ g j) : score m i f ≤ score m i g := by
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h i hi))
    (dot_mono fun _ hc => h _ (adj_lt hc))

def solveSlice (m : Nat) (a : List Nat) (order : List Nat)
    (lo hi : Nat → Nat) : List (List Nat) :=
  if goodBox m a lo hi then
    match order with
    | [] => [(digits m).map lo]
    | i :: rest => (List.range (hi i+1)).flatMap fun v =>
      solveSlice m a rest (Function.update lo i v) (Function.update hi i v)
  else []

theorem solveSlice_complete (m : Nat) (a : List Nat) (s : Nat → Nat)
    (hs : Admissible m a s) (order : List Nat) (ho : ∀ i ∈ order, i < 3^m)
    (lo hi : Nat → Nat) (hlo : ∀ i < 3^m, lo i ≤ s i)
    (hhi : ∀ i < 3^m, s i ≤ hi i)
    (he : ∀ i < 3^m, i ∉ order → lo i = s i) :
    (digits m).map s ∈ solveSlice m a order lo hi := by
  have hb : goodBox m a lo hi = true := by
    apply List.all_eq_true.mpr
    intro i h
    have hx := List.mem_range.mp h
    have h1 := (hs.2 i hx).1
    have h2 := (hs.2 i hx).2
    have hu := score_mono hx hhi
    have hl := score_mono hx hlo
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  induction order generalizing lo hi with
  | nil =>
    rw [solveSlice,ite_eq_left hb]
    apply List.mem_singleton.mpr
    apply List.map_congr_left
    intro x hx
    exact (he x (List.mem_range.mp hx) (by simp)).symm
  | cons i rest ih =>
    rw [solveSlice,ite_eq_left hb]
    apply List.mem_flatMap.mpr
    refine ⟨s i, List.mem_range.mpr (by have := hhi i (ho i (by simp)); omega), ?_⟩
    apply ih
    · intro k hk; exact ho k (by simp [hk])
    · intro k hk; by_cases e : k = i <;> simp [Function.update, e, hlo k hk]
    · intro k hk; by_cases e : k = i <;> simp [Function.update, e, hhi k hk]
    · intro k hk hn; by_cases e : k = i
      · simp [e]
      · simpa [e] using he k hk (by simp [e,hn])
    · apply List.all_eq_true.mpr
      intro k hk
      have hk' := List.mem_range.mp hk
      have hu := score_mono hk' (f:=s) (g:=Function.update hi i (s i)) (by
        intro x hx; by_cases e : x = i <;> simp [Function.update, e, hhi x hx])
      have hl := score_mono hk' (f:=Function.update lo i (s i)) (g:=s) (by
        intro x hx; by_cases e : x = i <;> simp [Function.update, e, hlo x hx])
      have := hs.2 k hk'
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      omega

def slices (m : Nat) (a order : List Nat) :=
  solveSlice m a order (fun _ => 0) (fun i => min (ar a i) (3^(4-m)))

def OrderOK (m : Nat) (o : List Nat) :=
  (o.all fun i => i < 3^m) && ((digits m).all fun i => o.contains i)

theorem slices_complete (m : Nat) (a order : List Nat) (oOK : OrderOK m order)
    (s : Nat → Nat) (h : Admissible m a s) : (digits m).map s ∈ slices m a order := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp oOK
  apply solveSlice_complete m a s h
  · intro i hi; exact of_decide_eq_true (List.all_eq_true.mp h1 i hi)
  · simp
  · exact h.1
  · intro i hi hn
    have := List.all_eq_true.mp h2 i (List.mem_range.mpr hi)
    simp [hn] at this

def merge (m : Nat) (x y z : List Nat) : List Nat :=
  (digits (m+1)).map fun i =>
    if i % 3=0 then ar x (i/3) else if i % 3=1 then ar y (i/3) else ar z (i/3)

def children (m : Nat) (a order : List Nat) : List (List Nat) :=
  let ss := slices m a order
  ss.flatMap fun x => ss.flatMap fun y => (ss.filter fun z => (digits m).all fun i =>
    ar x i + ar y i + ar z i == ar a i).map fun z => merge m x y z

theorem ar_digits (f : Nat → Nat) (m i : Nat) (hi : i < 3^m) :
    ar ((digits m).map f) i = f i := by simp [ar,digits,hi]

theorem possible_child (m : Nat) (hm : m < 4) (a o : List Nat) (ho : OrderOK m o)
    (h : Possible m a) : ∃ b ∈ children m a o, Possible (m+1) b := by
  obtain ⟨q,hs,ha⟩ := h
  let f := fun (j i : Nat) => q (m+1) (3*i+j)
  let A := fun j => (digits m).map (f j)
  have mem (j : Nat) (hj : j < 3) : A j ∈ slices m a o :=
    slices_complete m a o ho (f j) (sliceOK m hm q hs a ha j hj)
  refine ⟨merge m (A 0) (A 1) (A 2), ?_,q, ?_, ?_⟩
  · apply List.mem_flatMap.mpr; refine ⟨A 0,mem 0 (by decide), ?_⟩
    apply List.mem_flatMap.mpr; refine ⟨A 1,mem 1 (by decide), ?_⟩
    apply List.mem_map.mpr; refine ⟨A 2, ?_, rfl⟩
    apply List.mem_filter.mpr; refine ⟨mem 2 (by decide), ?_⟩
    apply List.all_eq_true.mpr; intro i hi
    have h := List.mem_range.mp hi
    simp only [A,ar_digits _ _ _ h,beq_iff_eq]
    simpa [f, ar] using ((hs.split m (by omega) hm i h).symm.trans (ha i h))
  · exact ⟨fun k hk => hs.split k (by omega), fun k hk => hs.cap k (by omega),
      fun k hk => hs.cover k (by omega)⟩
  · intro i hi
    change q (m+1) i = ar (merge m (A 0) (A 1) (A 2)) i
    rw [merge,ar_digits _ _ _ hi]
    have hd : i/3 < 3^m := by
      rw [Nat.pow_succ] at hi; omega
    simp only [A,ar_digits _ _ _ hd, f]
    split <;> (try split) <;> congr 1 <;> omega

def IsMap (m : Nat) (f : Nat → Nat) := ∀ i < 3^m,
  f i < 3^m ∧ ((adj m i).map f).Perm (adj m (f i))

def lift (f : Nat → Nat) (i : Nat) := 3*f (i/3) + i % 3

theorem lift_child (f : Nat → Nat) (i j : Nat) (h : j < 3) :
    lift f (3*i+j) = 3*f i+j := by
  simp only [lift, show (3*i+j)/3 = i by omega, show (3*i+j) % 3 = j by omega]

theorem lift_isMap (m : Nat) (hm : m < 4) (f : Nat → Nat) (h : IsMap m f) :
    IsMap (m+1) (lift f) := by
  intro i hi
  let u := i/3
  let j := i % 3
  have hj : j < 3 := Nat.mod_lt _ (by decide)
  have hu : u < 3^m := by dsimp [u]; rw [Nat.pow_succ] at hi; omega
  have e : i = 3*u+j := by dsimp [u,j]; omega
  have hfu := (h u hu).1
  rw [e,lift_child _ _ _ hj]
  constructor
  · rw [Nat.pow_succ]; omega
  · apply ((adjacent_child hm hu hj).map (lift f)).trans
    apply List.Perm.trans _ (adjacent_child hm hfu hj).symm
    rw [List.map_append,List.map_map,List.map_map]
    apply List.Perm.append
    · have eq : List.map ((lift f) ∘ fun y => 3*y+j) (adj m u) =
          List.map ((fun y => 3*y+j) ∘ f) (adj m u) := by
        apply List.map_congr_left
        intro x _; exact lift_child f x j hj
      rw [eq, ← List.map_map]
      exact ((h u hu).2).map _
    · have eq : List.map ((lift f) ∘ (fun l => 3*u+l)) ((List.range 3).filter (fun l => l != j)) =
          List.map (fun l => 3*f u+l) ((List.range 3).filter (fun l => l != j)) := by
        apply List.map_congr_left
        intro x hx
        exact lift_child f u x (List.mem_range.mp (List.mem_filter.mp hx).1)
      rw [eq]

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0 => f
  | k+1 => lift (iter f k)

theorem iter_isMap (m : Nat) (f : Nat → Nat) (h : IsMap m f) (d : Nat)
    (hd : m+d ≤ 4) : IsMap (m+d) (iter f d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact lift_isMap (m+d) (by omega) (iter f d) (ih (by omega))

def mapOK (m : Nat) (p : List Nat) : Bool := (digits m).all fun i =>
  (ar p i < 3^m) && decide (((adj m i).map (ar p)).Perm (adj m (ar p i)))

theorem relabel {m : Nat} {a b : List Nat} (p : List Nat) (hv : mapOK m p)
    (he : (digits m).map (fun i => ar a (ar p i)) = b) :
    Possible m a → Possible m b := by
  have h : IsMap m (ar p) := by
    intro i hi
    have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hv i (List.mem_range.mpr hi))
    exact ⟨of_decide_eq_true hh.1, of_decide_eq_true hh.2⟩
  rintro ⟨q,hs,ha⟩
  let t := fun k => iter (ar p) (k-m)
  have tmap (k : Nat) (hk : m ≤ k) (hl : k ≤ 4) : IsMap k (t k) := by
    have h' := iter_isMap m (ar p) h (k-m) (by omega)
    simpa [t, Nat.add_sub_of_le hk] using h'
  have child (k : Nat) (hk : m ≤ k) (i j : Nat) (hj : j < 3) :
      t (k+1) (3*i+j) = 3*t k i+j := by
    simp only [t,show k+1-m = (k-m)+1 by omega,iter,lift_child _ i j hj]
  refine ⟨fun k i => q k (t k i), ?_, ?_⟩
  · constructor
    · intro k hk hl i hi
      have hm := (tmap k hk (by omega) i hi).1
      have h0 := child k hk i 0 (by decide)
      simp at h0
      rw [h0,child k hk i 1 (by decide),child k hk i 2 (by decide)]
      exact hs.split k hk hl _ hm
    · intro k hk hl i hi; exact hs.cap k hk hl _ (tmap k hk hl i hi).1
    · intro k hk hl i hi
      have ⟨h1,h2⟩ := tmap k hk hl i hi
      have hp := (h2.map (q k)).sum_eq
      rw [List.map_map] at hp
      change _ ≤ _ + ((adj _ _).map ((q k) ∘ (t k))).sum
      rw [hp]; exact hs.cover k hk hl _ h1
  · intro i hi
    rw [← he]
    change q m (t m i) = ar ((digits m).map _) i
    rw [ar_digits _ _ _ hi]
    simpa [t,iter,ar] using ha _ (h i hi).1
end TernaryFiveCertificate
