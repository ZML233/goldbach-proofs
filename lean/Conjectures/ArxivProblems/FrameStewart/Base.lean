import Mathlib.Order.Bounds.Defs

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

section ModHanoiEvacuation

/-! Legal moves and shortest evacuations. Disk numbers increase with size.
The proofs use arbitrary numbers of disks and pegs, including five pegs. -/
namespace Hanoi

abbrev Board (n p : Nat) := Fin n → Fin p
abbrev Move (n p : Nat) := Fin n × Fin p

variable {n p : Nat}

def place (c : Board n p) (d : Fin n) (peg : Fin p) : Board n p :=
  fun i => if i = d then peg else c i

def Legal (c : Board n p) (m : Move n p) : Prop :=
  c m.1 ≠ m.2 ∧
    ∀ i, i < m.1 → c i ≠ c m.1 ∧ c i ≠ m.2

def run (c : Board n p) : List (Move n p) → Board n p
  | [] => c
  | (d, peg) :: ms => run (place c d peg) ms

def LegalPath (c : Board n p) : List (Move n p) → Prop
  | [] => True
  | (d, peg) :: ms => Legal c (d, peg) ∧ LegalPath (place c d peg) ms

/-- Includes both the starting board and the final board. -/
def Throughout (P : Board n p → Prop) (c : Board n p) : List (Move n p) → Prop
  | [] => P c
  | (d, peg) :: ms => P c ∧ Throughout P (place c d peg) ms

theorem throughout_of_prefixes {A : Board n p → Prop} (c : Board n p) (ms : List (Move n p))
    (h : ∀ xs ys, ms = xs ++ ys → A (run c xs)) : Throughout A c ms := by
  induction ms generalizing c with
  | nil => exact h [] [] rfl
  | cons m ms ih =>
    exact ⟨h [] (m::ms) rfl, ih _ (fun xs ys eq => h (m::xs) ys (by simp [eq]))⟩

theorem Throughout.mono {A B : Board n p → Prop} {c : Board n p} {ms : List (Move n p)}
    (h : Throughout A c ms) (step : ∀ u, A u → B u) : Throughout B c ms := by
  induction ms generalizing c with
  | nil => exact step c h
  | cons _ _ ih => exact ⟨step c h.1,ih h.2⟩

def Evacuated (allowed : Fin p → Prop) (c : Board n p) : Prop :=
  ∀ i, allowed (c i)

structure Shortest (allowed : Fin p → Prop) (c : Board n p) (ms : List (Move n p)) : Prop where
  legal : LegalPath c ms
  evacuated : Evacuated allowed (run c ms)
  minimal : ∀ ks, LegalPath c ks → Evacuated allowed (run c ks) → ms.length ≤ ks.length

/-- Minimizing among subsequences also preserves any original per-disk move caps. -/
structure Pruned (allowed : Fin p → Prop) (c : Board n p) (ms : List (Move n p)) : Prop where
  legal : LegalPath c ms
  evacuated : Evacuated allowed (run c ms)
  minimal : ∀ ks, ks.Sublist ms → LegalPath c ks → Evacuated allowed (run c ks) → ms.length ≤ ks.length

theorem Shortest.pruned {B : Fin p → Prop} {c : Board n p} {ms : List (Move n p)}
    (h : Shortest B c ms) : Pruned B c ms := ⟨h.legal,h.evacuated,fun ks _ => h.minimal ks⟩

theorem run_append (c : Board n p) (xs ys : List (Move n p)) :
    run c (xs ++ ys) = run (run c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons m xs ih => exact ih _

theorem legalPath_append (c : Board n p) (xs ys : List (Move n p)) :
    LegalPath c (xs ++ ys) ↔ LegalPath c xs ∧ LegalPath (run c xs) ys := by
  induction xs generalizing c with
  | nil => simp [LegalPath, run]
  | cons m xs ih => simp [LegalPath, run, ih, and_assoc]

theorem shortest_suffix {allowed : Fin p → Prop} {c : Board n p} {xs ys : List (Move n p)}
    (h : Shortest allowed c (xs ++ ys)) : Shortest allowed (run c xs) ys := by
  obtain ⟨hx, hy⟩ := (legalPath_append ..).mp h.legal
  refine ⟨hy, by simpa [run_append] using h.evacuated, ?_⟩
  intro ks hk he
  have hlen := h.minimal (xs ++ ks) ((legalPath_append ..).mpr ⟨hx, hk⟩)
    (by simpa [run_append] using he)
  simpa using hlen

def LargerAvoid (s : Fin n) (peg : Fin p) (c : Board n p) : Prop :=
  ∀ d, s < d → c d ≠ peg

def omitDisk (s : Fin n) (ms : List (Move n p)) : List (Move n p) :=
  ms.filter (fun m => m.1 != s)

private theorem place_same (c : Board n p) (s : Fin n) (a b : Fin p) :
    place (place c s a) s b = place c s b := by
  funext i
  by_cases hi : i = s <;> simp [place, hi]

private theorem place_comm (c : Board n p) {d s : Fin n} (h : d ≠ s) (a b : Fin p) :
    place (place c s a) d b = place (place c d b) s a := by
  funext i
  by_cases hi : i = s
  · subst i; simp [place, Ne.symm h]
  · simp [place, hi]

private theorem legal_pinned_step {c : Board n p} {s d : Fin n} {peg dst : Fin p}
    (hd : d ≠ s) (hm : Legal c (d, dst))
    (before : LargerAvoid s peg c) (after : LargerAvoid s peg (place c d dst)) :
    Legal (place c s peg) (d, dst) := by
  have hsrc : place c s peg d = c d := by simp [place, hd]
  refine ⟨by simpa [hsrc] using hm.1, ?_⟩
  intro i hi
  by_cases his : i = s
  · subst i
    have hdst := after d hi
    simp [place] at hdst
    simpa [place, hd] using And.intro (Ne.symm (before d hi)) (Ne.symm hdst)
  · simpa [place, his, hd] using hm.2 i hi

/-- Freeze disk s on peg, deleting just its moves. Every remaining move is legal,
and every other disk reaches its original endpoint. -/
theorem replay_pinned {c : Board n p} {s : Fin n} {peg : Fin p} {ms : List (Move n p)}
    (legal : LegalPath c ms) (avoids : Throughout (LargerAvoid s peg) c ms) :
    LegalPath (place c s peg) (omitDisk s ms) ∧
    run (place c s peg) (omitDisk s ms) = place (run c ms) s peg := by
  induction ms generalizing c with
  | nil => exact ⟨True.intro, rfl⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    obtain ⟨hstep, htail⟩ := legal
    obtain ⟨hbefore, hrest⟩ := avoids
    obtain ⟨hl, he⟩ := ih htail hrest
    by_cases hd : d = s
    · subst d
      simpa [omitDisk, run, place_same] using And.intro hl he
    · have hafter : LargerAvoid s peg (place c d dst) := by
        cases ms with
        | nil => exact hrest
        | cons _ _ => exact hrest.1
      have hmove := legal_pinned_step hd hstep hbefore hafter
      simpa [omitDisk, LegalPath, run, hd, place_comm c hd] using
        And.intro (And.intro hmove hl) he

private theorem omit_shorter {s : Fin n} {ms : List (Move n p)}
    (hm : ∃ m ∈ ms, m.1 = s) : (omitDisk s ms).length < ms.length := by
  induction ms with
  | nil => simp at hm
  | cons m ms ih =>
    by_cases hd : m.1 = s
    · simpa [omitDisk, hd] using Nat.lt_succ_of_le
        (List.length_filter_le (fun a : Move n p => a.1 != s) ms)
    · have htail : ∃ a ∈ ms, a.1 = s := by
        obtain ⟨a, ha, has⟩ := hm
        rcases List.mem_cons.mp ha with h | h
        · exact False.elim (hd (h ▸ has))
        · exact ⟨a, h, has⟩
      simpa [omitDisk, hd] using Nat.succ_lt_succ (ih htail)

theorem throughout_suffix (P : Board n p → Prop) (c : Board n p) (xs ys : List (Move n p))
    (h : Throughout P c (xs ++ ys)) : Throughout P (run c xs) ys := by
  induction xs generalizing c with
  | nil => exact h
  | cons m xs ih => exact ih _ h.2

/-- At any visit to an allowed peg by its largest visitor, that disk has no
further moves on a shortest evacuation. The initial segment can be empty. -/
theorem Pruned.largest_stays {allowed : Fin p → Prop} {c : Board n p}
    {xs ys : List (Move n p)} {s : Fin n} {peg : Fin p}
    (h : Pruned allowed c (xs ++ ys)) (hp : allowed peg)
    (visit : run c xs s = peg) (largest : Throughout (LargerAvoid s peg) c (xs ++ ys)) :
    ∀ m ∈ ys, m.1 ≠ s := by
  obtain ⟨first,tail⟩ := (legalPath_append ..).mp h.legal
  have evacuated : Evacuated allowed (run (run c xs) ys) := by simpa [run_append] using h.evacuated
  obtain ⟨hl, he⟩ := replay_pinned tail (throughout_suffix _ _ _ _ largest)
  have start : place (run c xs) s peg = run c xs := by
    funext i
    by_cases hi : i = s
    · simpa [place, hi] using visit.symm
    · simp [place, hi]
  rw [start] at hl he
  have goal : Evacuated allowed (run (run c xs) (omitDisk s ys)) := by
    rw [he]
    intro i
    by_cases hi : i = s
    · simpa [place, hi] using hp
    · simpa [place, hi] using evacuated i
  have size := h.minimal (xs++omitDisk s ys) (List.filter_sublist.append_left xs)
    ((legalPath_append ..).mpr ⟨first,hl⟩) (by simpa [run_append] using goal)
  have hlen : ys.length ≤ (omitDisk s ys).length := by simpa using size
  intro m hm hd
  exact (Nat.not_lt_of_ge hlen) (omit_shorter ⟨m, hm, hd⟩)

theorem largest_visitor_stays {allowed : Fin p → Prop} {c : Board n p}
    {xs ys : List (Move n p)} {s : Fin n} {peg : Fin p}
    (h : Shortest allowed c (xs ++ ys)) (hp : allowed peg)
    (visit : run c xs s = peg) (largest : Throughout (LargerAvoid s peg) c (xs ++ ys)) :
    ∀ m ∈ ys, m.1 ≠ s := h.pruned.largest_stays hp visit largest

/-- A disk absent from a move list stays on its initial peg. -/
theorem run_stationary (c : Board n p) (i : Fin n) (ms : List (Move n p))
    (fixed : ∀ m ∈ ms, m.1 ≠ i) : run c ms i = c i := by
  induction ms generalizing c with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    have hd := fixed (d, dst) List.mem_cons_self
    have ht := ih (place c d dst) (fun m hm => fixed m (List.mem_cons_of_mem _ hm))
    simpa [run, place, Ne.symm hd] using ht

/-- It suffices to inspect the final board to identify a forbidden peg for
all disks larger than the final bottom. Descending through the disk sizes
turns a putative visit into a visit by a disk forced to stay there. -/
theorem Pruned.larger_avoid {allowed : Fin p → Prop} {c : Board n p}
    {ms : List (Move n p)} {b : Fin n} {peg : Fin p} (h : Pruned allowed c ms)
    (usable : allowed peg) (bottom : LargerAvoid b peg (run c ms)) :
    Throughout (LargerAvoid b peg) c ms := by
  have avoid : ∀ k (s : Fin n), n-s.val = k → b < s →
      ∀ xs ys, ms = xs ++ ys → run c xs s ≠ peg := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro s hk bs xs ys eq visit
      have larger : Throughout (LargerAvoid s peg) c ms := by
        apply throughout_of_prefixes
        intro pre post split d sd
        have smallerRank : n-d.val < k := by have := d.isLt; change s.val < d.val at sd; omega
        exact ih (n-d.val) smallerRank d rfl (Fin.lt_trans bs sd) pre post split
      have stay := Pruned.largest_stays (eq ▸ h) usable visit (eq ▸ larger)
      apply bottom s bs
      rwa [eq,run_append,run_stationary _ s ys stay]
  exact throughout_of_prefixes _ _ (fun xs ys eq s bs => avoid _ s rfl bs xs ys eq)

theorem larger_avoid_of_final_bottom {allowed : Fin p → Prop} {c : Board n p}
    {ms : List (Move n p)} {b : Fin n} {peg : Fin p} (h : Shortest allowed c ms)
    (usable : allowed peg) (bottom : LargerAvoid b peg (run c ms)) :
    Throughout (LargerAvoid b peg) c ms := h.pruned.larger_avoid usable bottom

/-- A larger disk initially off the peg of a stationary smaller disk cannot
end up on that peg. Disk numbers need not be consecutive. -/
theorem blocked_larger_stays_off (c : Board n p) {i j : Fin n} (hij : i < j)
    (ms : List (Move n p)) (legal : LegalPath c ms) (fixed : ∀ m ∈ ms, m.1 ≠ i)
    (apart : c j ≠ c i) : run c ms j ≠ c i := by
  induction ms generalizing c with
  | nil => exact apart
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    have hd := fixed (d, dst) List.mem_cons_self
    have hi : place c d dst i = c i := by simp [place, Ne.symm hd]
    have hnext : place c d dst j ≠ place c d dst i := by
      rw [hi]
      by_cases hj : j = d
      · subst d
        simpa [place] using Ne.symm ((legal.1.2 i hij).2)
      · simpa [place, hj] using apart
    have ht := ih (place c d dst) legal.2 (fun m hm => fixed m (List.mem_cons_of_mem _ hm)) hnext
    simpa [run, hi] using ht

theorem larger_wait_for_departure (c : Board n p) (b : Fin n) (src : Fin p)
    (xs : List (Move n p)) (hstack : ∀ d, b ≤ d → c d = src)
    (legal : LegalPath c xs) (fixed : ∀ m ∈ xs, m.1 ≠ b) :
    ∀ d, b ≤ d → run c xs d = src := by
  induction xs generalizing c with
  | nil => exact hstack
  | cons m xs ih =>
    obtain ⟨j, dst⟩ := m
    apply ih (place c j dst) _ legal.2 (fun m hm => fixed m (List.mem_cons_of_mem _ hm))
    intro d hbd
    have hdj : d ≠ j := by
      intro he
      subst j
      have hdb : d ≠ b := fixed (d, dst) List.mem_cons_self
      have hlt : b < d := by omega
      exact (legal.1.2 b hlt).1 ((hstack b (Fin.le_refl _)).trans (hstack d hbd).symm)
    simpa [place, hdj] using hstack d hbd

/-- Cut a legal evacuation from a complete tower at the first move of disk b.
If every occupied terminal peg has a bottom disk at least as large as b, then
every smaller disk moves in the strict suffix. This holds even for nonshortest
paths and counts no move in the initial segment or at the cut. -/
theorem all_smaller_move_after_first_departure (src dst : Fin p) (b : Fin n)
    (xs ys : List (Move n p))
    (firstMove : ∀ m ∈ xs, m.1 ≠ b)
    (legal : LegalPath (fun _ => src) (xs ++ (b, dst) :: ys))
    (bottom : ∀ i, ∃ d, b ≤ d ∧
      run (fun _ => src) (xs ++ (b, dst) :: ys) d =
      run (fun _ => src) (xs ++ (b, dst) :: ys) i) :
    ∀ i, i < b → ∃ m ∈ ys, m.1 = i := by
  let before := run (fun _ => src) xs
  let after := place before b dst
  obtain ⟨hpre, hrest⟩ := (legalPath_append ..).mp legal
  have hmove : Legal before (b, dst) := hrest.1
  have htail : LegalPath after ys := hrest.2
  have hstack : ∀ d, b ≤ d → before d = src :=
    larger_wait_for_departure _ _ _ xs (by intros; rfl) hpre firstMove
  intro i hib
  classical
  apply Classical.byContradiction
  intro missing
  have fixed : ∀ m ∈ ys, m.1 ≠ i := fun m hm hi => missing ⟨m, hm, hi⟩
  have hib' : i ≠ b := by omega
  have hi : after i = before i := by simp [after, place, hib']
  obtain ⟨d, hbd, hsame⟩ := bottom i
  have hfinal : run after ys d = run after ys i := by simpa [run_append, run, after, before] using hsame
  have apart : after d ≠ after i := by
    rw [hi]
    by_cases he : d = b
    · subst d
      simpa [after, place] using Ne.symm ((hmove.2 i hib).2)
    · have hsrc : before i ≠ src := by simpa [hstack b (Fin.le_refl _)] using (hmove.2 i hib).1
      simpa [after, place, he, hstack d hbd] using Ne.symm hsrc
  exact blocked_larger_stays_off after (i := i) (j := d) (by omega) ys htail fixed apart
    (hfinal.trans (run_stationary after i ys fixed))

/-! Projection onto the disks strictly smaller than b. -/

def belowIndex (b : Fin n) (i : Fin b.val) : Fin n :=
  ⟨i.val, Nat.lt_trans i.isLt b.isLt⟩

def belowBoard (b : Fin n) (c : Board n p) : Board b.val p := fun i => c (belowIndex b i)

def belowMoves (b : Fin n) : List (Move n p) → List (Move b.val p)
  | [] => []
  | (d, dst) :: ms =>
    if hd : d.val < b.val then (⟨d.val, hd⟩, dst) :: belowMoves b ms else belowMoves b ms

private theorem below_place_kept (b d : Fin n) (hd : d.val < b.val) (c : Board n p) (dst : Fin p) :
    belowBoard b (place c d dst) = place (belowBoard b c) ⟨d.val, hd⟩ dst := by
  funext i
  simp only [belowBoard, place]
  have he : belowIndex b i = d ↔ i = ⟨d.val, hd⟩ := by simp [belowIndex, Fin.ext_iff]
  simp [he]

theorem below_place_dropped (b d : Fin n) (hd : ¬ d.val < b.val) (c : Board n p)
    (dst : Fin p) : belowBoard b (place c d dst) = belowBoard b c := by
  funext i
  have he : belowIndex b i ≠ d := by
    intro h
    exact hd ((congrArg Fin.val h) ▸ i.isLt)
  simp [belowBoard, place, he]

/-- Erasing all larger moves preserves legality and commutes with the endpoint. -/
theorem project_below (b : Fin n) (c : Board n p) (ms : List (Move n p)) (h : LegalPath c ms) :
    LegalPath (belowBoard b c) (belowMoves b ms) ∧
    run (belowBoard b c) (belowMoves b ms) = belowBoard b (run c ms) := by
  induction ms generalizing c with
  | nil => exact ⟨True.intro, rfl⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    obtain ⟨hl, he⟩ := ih (place c d dst) h.2
    by_cases hd : d.val < b.val
    · have hmove : Legal (belowBoard b c) (⟨d.val, hd⟩, dst) :=
        ⟨h.1.1, fun i hi => h.1.2 (belowIndex b i) hi⟩
      rw [below_place_kept b d hd] at hl he
      simpa [belowMoves, hd, LegalPath, run] using And.intro (And.intro hmove hl) he
    · rw [below_place_dropped b d hd] at hl he
      simpa [belowMoves, hd, run] using And.intro hl he

theorem below_retains_visit {b : Fin n} (i : Fin b.val) {ms : List (Move n p)}
    (moved : ∃ m ∈ ms, m.1 = belowIndex b i) :
    ∃ m ∈ belowMoves b ms, m.1 = i := by
  induction ms with
  | nil => simp at moved
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    obtain ⟨m, hm, hmoved⟩ := moved
    rcases List.mem_cons.mp hm with h | h
    · subst m
      change d = belowIndex b i at hmoved
      subst d
      simp [belowMoves, belowIndex, i.isLt]
    · obtain ⟨m', hm', hi⟩ := ih ⟨m, h, hmoved⟩
      refine ⟨m', ?_, hi⟩
      by_cases hd : d.val < b.val
      · simpa [belowMoves, hd] using Or.inr hm' (a := m' = (⟨d.val, hd⟩, dst))
      · simpa [belowMoves, hd] using hm'

theorem belowMoves_length_le (b : Fin n) (ms : List (Move n p)) :
    (belowMoves b ms).length ≤ ms.length := by
  induction ms with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    obtain ⟨d,dst⟩ := m
    simp only [belowMoves,List.length_cons]
    split <;> (try simp only [List.length_cons]) <;> omega

/-- A lower bound for a legal path with arbitrary endpoints on which every disk moves. -/
def EssentialLowerBound (n p G : Nat) : Prop :=
  ∀ (c : Board n p) (ms : List (Move n p)), LegalPath c ms →
    (∀ i, ∃ m ∈ ms, m.1 = i) → G ≤ ms.length

theorem EssentialLowerBound.mono {u y G : Nat} (bound : EssentialLowerBound u p G)
    (le : u ≤ y) : EssentialLowerBound y p G := by
  induction le with
  | refl => exact bound
  | @step y _ ih =>
    intro c ms legal moved
    let b := Fin.last y
    have cost := ih (belowBoard b c) (belowMoves b ms) (project_below b c ms legal).1
      (fun i => below_retains_visit (b := b) i (moved (belowIndex b i)))
    exact Nat.le_trans cost (belowMoves_length_le b ms)

/-- Any essential-distance lower bound for the b smaller disks applies to their
own moves after the cut. No move of disk b or of a larger disk is counted. -/
theorem after_departure_lower_bound (src dst : Fin p) (b : Fin n)
    (xs ys : List (Move n p)) (G : Nat) (bound : EssentialLowerBound b.val p G)
    (firstMove : ∀ m ∈ xs, m.1 ≠ b)
    (legal : LegalPath (fun _ => src) (xs ++ (b, dst) :: ys))
    (bottom : ∀ i, ∃ d, b ≤ d ∧
      run (fun _ => src) (xs ++ (b, dst) :: ys) d =
      run (fun _ => src) (xs ++ (b, dst) :: ys) i) :
    G ≤ (belowMoves b ys).length := by
  have moved := all_smaller_move_after_first_departure src dst b xs ys firstMove legal bottom
  have tail := ((legalPath_append ..).mp legal).2.2
  apply bound _ _ (project_below b _ ys tail).1
  intro i
  exact below_retains_visit i (moved (belowIndex b i) i.isLt)

theorem Throughout.finish {A : Board n p → Prop} {c : Board n p} {ms : List (Move n p)}
    (h : Throughout A c ms) : A (run c ms) := by
  induction ms generalizing c with
  | nil => exact h
  | cons m ms ih => exact ih h.2

end Hanoi

end ModHanoiEvacuation

section ModHanoiRoundTrip

/-! Two disjoint evacuations at a move using a designated peg.
Disk numbers increase with size. Positions and paths are as in HanoiEvacuation. -/
namespace Hanoi

variable {n p h : Nat}

/-- Reverse a legal path, recovering each move's source from the board on
which it was made. Swapping pegs is unnecessary. -/
theorem path_backwards_counts (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ back, LegalPath (run c ms) back ∧ run (run c ms) back = c ∧ back.length = ms.length ∧
      ∀ d, back.countP (fun m => m.1 == d)=ms.countP (fun m => m.1 == d) := by
  induction ms generalizing c with
  | nil => exact ⟨[], True.intro, rfl, rfl, by simp⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    obtain ⟨step, tail⟩ := legal
    obtain ⟨back, hb, he, hl, counts⟩ := ih _ tail
    have undo : Legal (place c d dst) (d, c d) := by
      refine ⟨by simpa [place] using Ne.symm step.1, ?_⟩
      intro i hi
      change i < d at hi
      have hd : i ≠ d := by omega
      simpa [place, hd] using (step.2 i hi).symm
    have restore : place (place c d dst) d (c d) = c := by
      funext i
      by_cases hi : i = d <;> simp [place, hi]
    refine ⟨back ++ [(d, c d)], (legalPath_append ..).mpr ⟨hb, ?_⟩, ?_, ?_, ?_⟩
    · rw [show run c ((d, dst) :: ms) = run (place c d dst) ms from rfl, he]
      exact ⟨undo, True.intro⟩
    · simpa only [run_append, run, he] using restore
    · simp [hl]
    · intro i
      simp [List.countP_cons,counts]

theorem path_backwards_with_visits (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ back, LegalPath (run c ms) back ∧ run (run c ms) back = c ∧ back.length = ms.length ∧
      ∀ d, (∃ m ∈ ms, m.1 = d) → ∃ a ∈ back, a.1 = d := by
  obtain ⟨back,hb,he,len,counts⟩ := path_backwards_counts c ms legal
  refine ⟨back,hb,he,len,fun d ⟨m,hm,eq⟩ => ?_⟩
  have pos : 0 < ms.countP (fun m => m.1 == d) := List.countP_pos_iff.mpr ⟨m,hm,by simp [eq]⟩
  rw [←counts] at pos
  obtain ⟨m,hm,eq⟩ := List.countP_pos_iff.mp pos
  exact ⟨m,hm,by simpa using eq⟩

theorem path_backwards (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ back, LegalPath (run c ms) back ∧ run (run c ms) back = c ∧ back.length = ms.length := by
  obtain ⟨back,hl,he,hc,_⟩ := path_backwards_with_visits c ms legal
  exact ⟨back,hl,he,hc⟩

/-- Project to any increasing choice of disks. The replay uses at most the
moves charged to a predicate containing the chosen disks. -/
theorem project_selected_throughout (f : Fin h → Fin n)
    (order : ∀ i j, i < j → f i < f j) (charge : Fin n → Bool)
    (selected : ∀ i, charge (f i) = true)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (P : Board h p → Prop) (inv : Throughout (fun u => P (u ∘ f)) c ms) :
    ∃ replay, LegalPath (c ∘ f) replay ∧ run (c ∘ f) replay = (run c ms) ∘ f ∧
      replay.length ≤ ms.countP (fun m => charge m.1) ∧ Throughout P (c ∘ f) replay := by
  have inj (i j : Fin h) (he : f i = f j) : i = j := by
    by_cases hl : i < j
    · have := order i j hl; omega
    by_cases hr : j < i
    · have := order j i hr; omega
    omega
  induction ms generalizing c with
  | nil => exact ⟨[], True.intro, rfl, Nat.le_refl _, inv⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    obtain ⟨step, tail⟩ := legal
    obtain ⟨replay, hl, he, count, stays⟩ := ih _ tail inv.2
    by_cases hit : ∃ i, f i = d
    · obtain ⟨i, rfl⟩ := hit
      have update : place c (f i) dst ∘ f = place (c ∘ f) i dst := by
        funext j
        by_cases hj : j = i
        · simp [place, hj]
        · have hne : f j ≠ f i := fun e => hj (inj j i e)
          simp [Function.comp_apply, place, hj, hne]
      rw [update] at hl he stays
      have hmove : Legal (c ∘ f) (i, dst) :=
        ⟨step.1, fun j hj => step.2 (f j) (order j i hj)⟩
      exact ⟨(i, dst) :: replay, ⟨hmove, hl⟩, he,
        by simpa [List.countP_cons, selected] using Nat.succ_le_succ count, inv.1, stays⟩
    · have update : place c d dst ∘ f = c ∘ f := by
        funext i
        have hne : f i ≠ d := fun e => hit ⟨i, e⟩
        simp [Function.comp_apply, place, hne]
      rw [update] at hl he stays
      refine ⟨replay, hl, he, ?_, stays⟩
      simp only [List.countP_cons]
      split <;> omega

theorem project_selected (f : Fin h → Fin n)
    (order : ∀ i j, i < j → f i < f j) (charge : Fin n → Bool)
    (selected : ∀ i, charge (f i) = true)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ replay, LegalPath (c ∘ f) replay ∧ run (c ∘ f) replay = (run c ms) ∘ f ∧
      replay.length ≤ ms.countP (fun m => charge m.1) := by
  obtain ⟨ys,hl,he,hc,_⟩ := project_selected_throughout f order charge selected c ms legal
    (fun _ => True) (throughout_of_prefixes c ms (fun _ _ _ => True.intro))
  exact ⟨ys,hl,he,hc⟩

/-- Count only the smaller disks away from P. At a marked time this is bounded
by the manuscript's bound K on all small disks away from P. -/
def outsideBelow (x : Fin n) (P : Fin p) (c : Board n p) : Nat :=
  (List.finRange x.val).countP (fun i => !(c (belowIndex x i) == P))

private theorem choose_below (x : Fin n) (keep : Fin n → Bool) (size : Nat)
    (enough : size ≤ ((List.finRange x.val).filter (keep ∘ belowIndex x)).length) :
    ∃ f : Fin size → Fin n, (∀ i j, i < j → f i < f j) ∧
      (∀ i, f i < x) ∧ ∀ i, keep (f i) = true := by
  let disks := (List.finRange x.val).filter (keep ∘ belowIndex x)
  have sorted : (List.finRange x.val).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa using hij
  have sd : disks.Pairwise (· < ·) := sorted.filter _
  have within (i : Fin size) : i.val < disks.length := Nat.lt_of_lt_of_le i.isLt enough
  let atIndex (i : Fin size) := disks[i.val]'(within i)
  refine ⟨fun i => belowIndex x (atIndex i), ?_, fun i => (atIndex i).isLt, ?_⟩
  · intro i j hij
    exact List.pairwise_iff_getElem.mp sd _ _ (within i) (within j) hij
  · intro i
    have mem : atIndex i ∈ disks := List.getElem_mem (within i)
    exact (List.mem_filter.mp mem).2

private theorem choose_on_peg (x : Fin n) (P : Fin p) (c : Board n p) (K : Nat)
    (outside : outsideBelow x P c ≤ K) :
    ∃ f : Fin (x.val - K) → Fin n, (∀ i j, i < j → f i < f j) ∧
      (∀ i, f i < x) ∧ ∀ i, c (f i) = P := by
  let onPeg := fun i => c i == P
  have splitCount := List.length_eq_countP_add_countP (onPeg ∘ belowIndex x) (l := List.finRange x.val)
  have hlength : x.val = ((List.finRange x.val).filter (onPeg ∘ belowIndex x)).length +
      outsideBelow x P c := by
    simpa only [List.length_finRange, outsideBelow, List.countP_eq_length_filter,
      decide_not, Bool.decide_eq_true, onPeg, Function.comp_def] using splitCount
  obtain ⟨f, hf, small, kept⟩ := choose_below x onPeg (x.val-K) (by omega)
  exact ⟨f, hf, small, fun i => beq_iff_eq.mp (kept i)⟩

/-- An evacuation starts with the entire chosen tower on P and finishes with
both P and Q empty. The endpoint on the other pegs is unrestricted. -/
def EvacuationLength (h : Nat) (P Q : Fin p) (l : Nat) : Prop :=
  ∃ ms : List (Move h p), LegalPath (fun _ => P) ms ∧
    Evacuated (fun peg => peg ≠ P ∧ peg ≠ Q) (run (fun _ => P) ms) ∧ ms.length = l

theorem least_witness {A : Nat → Prop} (ex : ∃ k, A k) :
    ∃ k, A k ∧ ∀ j, A j → k ≤ j := by
  obtain ⟨k, hk⟩ := ex
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j < k ∧ A j
    · obtain ⟨j, hj, ha⟩ := h
      exact ih j hj ha
    · exact ⟨k, hk, fun j hj => by
        by_cases hlt : j < k
        · exact False.elim (h ⟨j, hlt, hj⟩)
        · omega⟩

/-- Pick the smallest of the bottom disks of all occupied final pegs. -/
theorem smallest_bottom (c : Board n p) (pos : 0 < n) :
    ∃ b, LargerAvoid b (c b) c ∧ ∀ i, ∃ d, b ≤ d ∧ c d = c i := by
  have onPeg (i : Fin n) : ∃ d, c d = c i ∧ LargerAvoid d (c d) c := by
    let A := fun k => ∃ d : Fin n, k+d.val=n ∧ c d=c i
    have ex : ∃ k, A k := ⟨n-i.val,i,by have := i.isLt; omega,rfl⟩
    obtain ⟨k,⟨d,sum,same⟩,least⟩ := least_witness ex
    refine ⟨d,same,?_⟩
    intro e he eq
    have smaller := least (n-e.val) ⟨e,by have := e.isLt; omega,eq.trans same⟩
    omega
  let B := fun k => ∃ b : Fin n, b.val=k ∧ LargerAvoid b (c b) c
  obtain ⟨b,_,hb⟩ := onPeg ⟨0,pos⟩
  obtain ⟨k,⟨b,rank,hb⟩,least⟩ := least_witness (show ∃ k, B k from ⟨_,b,rfl,hb⟩)
  refine ⟨b,hb,?_⟩
  intro i
  obtain ⟨d,peg,hd⟩ := onPeg i
  have le := least d.val ⟨d,rfl,hd⟩
  exact ⟨d,show b.val ≤ d.val by omega,peg⟩

/-- Minimum for this ordered pair of pegs, with zero as the default on an
unreachable instance. Every use below constructs a feasible evacuation. -/
noncomputable def evacuationDistance (h : Nat) (P Q : Fin p) : Nat := by
  classical
  exact if ex : ∃ k, EvacuationLength h P Q k then (least_witness ex).choose else 0

theorem evacuationDistance_spec {P Q : Fin p} {l : Nat} (feasible : EvacuationLength h P Q l) :
    EvacuationLength h P Q (evacuationDistance h P Q) ∧ evacuationDistance h P Q ≤ l := by
  have ex : ∃ k, EvacuationLength h P Q k := ⟨l, feasible⟩
  simp only [evacuationDistance, dite_eq_left ex]
  exact ⟨(least_witness ex).choose_spec.1, (least_witness ex).choose_spec.2 _ feasible⟩

def movesBelow (x : Fin n) (ms : List (Move n p)) : Nat :=
  ms.countP (fun m => decide (m.1 < x))

/-- At the reuse of P by disk x, the disks selected at the two marked boards
may be different. Each side still pays for its own evacuation of x-K disks.
The middle move itself belongs to neither count. -/
theorem peg_reuse_two_evacuations (x : Fin n) (P Q dst : Fin p) (K : Nat)
    (c : Board n p) (left right : List (Move n p))
    (legal : LegalPath c (left ++ (x, dst) :: right))
    (uses : (run c left x = P ∧ dst = Q) ∨ (run c left x = Q ∧ dst = P))
    (atLeft : outsideBelow x P c ≤ K)
    (atRight : outsideBelow x P (run c (left ++ (x, dst) :: right)) ≤ K) :
    evacuationDistance (x.val-K) P Q ≤ movesBelow x left ∧
    evacuationDistance (x.val-K) P Q ≤ movesBelow x right := by
  let before := run c left
  let after := place before x dst
  have ⟨hl, hr⟩ := (legalPath_append ..).mp legal
  have hm : Legal before (x, dst) := hr.1
  have clear (d : Fin n) (hd : d < x) : before d ≠ P ∧ before d ≠ Q := by
    obtain ⟨hs, ht⟩ := hm.2 d hd
    rcases uses with ⟨a, b⟩ | ⟨a, b⟩ <;> change before x = _ at a
    · exact ⟨a ▸ hs, b ▸ ht⟩
    · exact ⟨b ▸ ht, a ▸ hs⟩
  obtain ⟨f, hf, small, starts⟩ := choose_on_peg x P c K atLeft
  obtain ⟨out, ho, hout, nout⟩ := project_selected f hf (fun d => decide (d < x))
    (fun i => decide_eq_true (small i)) c left hl
  have startEq : c ∘ f = fun _ => P := funext starts
  rw [startEq] at ho hout
  have feasibleOut : EvacuationLength (x.val-K) P Q out.length := by
    refine ⟨out, ho, ?_, rfl⟩
    rw [hout]
    exact fun i => clear _ (small i)
  have rightOutside : outsideBelow x P (run after right) ≤ K := by
    simpa only [run_append, run, after, before] using atRight
  obtain ⟨g, hg, small', ends⟩ := choose_on_peg x P (run after right) K rightOutside
  obtain ⟨ret, hret, endpoint, nret⟩ := project_selected g hg (fun d => decide (d < x))
    (fun i => decide_eq_true (small' i)) after right hr.2
  obtain ⟨back, hb, restored, nback⟩ := path_backwards _ _ hret
  have endEq : run (after ∘ g) ret = fun _ => P := endpoint.trans (funext ends)
  rw [endEq] at hb restored
  have feasibleBack : EvacuationLength (x.val-K) P Q ret.length := by
    refine ⟨back, hb, ?_, nback⟩
    rw [restored]
    intro i
    have ne : g i ≠ x := by have := small' i; omega
    simpa [after, Function.comp_apply, place, ne] using clear _ (small' i)
  exact ⟨Nat.le_trans (evacuationDistance_spec feasibleOut).2 nout,
    Nat.le_trans (evacuationDistance_spec feasibleBack).2 nret⟩

private theorem disjoint_charges (x : Fin n) (Y charge : Fin n → Bool)
    (separate : ∀ d, Y d = true → x < d)
    (covers : ∀ d, d < x ∨ Y d = true → charge d = true) (ms : List (Move n p)) :
    movesBelow x ms + ms.countP (fun m => Y m.1) ≤ ms.countP (fun m => charge m.1) := by
  induction ms with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    simp only [movesBelow,List.countP_cons] at ih ⊢
    by_cases hs : m.1 < x
    · have paid := covers m.1 (Or.inl hs)
      have hy : Y m.1 = false := by cases he : Y m.1 <;> first | rfl | have := separate _ he; omega
      simp [hs,hy,paid]; omega
    · cases hy : Y m.1 with
      | true => simp [hs,covers m.1 (Or.inr hy)]; omega
      | false => simp [hs]; split <;> omega

/-- The two evacuations and the tracked moves have disjoint disk ranks.
Only moves accepted by the charge predicate enter the budget. -/
theorem peg_reuse_charged (x : Fin n) (P Q dst : Fin p) (K : Nat)
    (c : Board n p) (lead left right trail : List (Move n p))
    (legal : LegalPath (run c lead) (left ++ (x,dst) :: right))
    (uses : (run (run c lead) left x = P ∧ dst = Q) ∨
            (run (run c lead) left x = Q ∧ dst = P))
    (atLeft : outsideBelow x P (run c lead) ≤ K)
    (atRight : outsideBelow x P (run (run c lead) (left ++ (x,dst) :: right)) ≤ K)
    (Y charge : Fin n → Bool) (separate : ∀ d, Y d = true → x < d)
    (covers : ∀ d, d < x ∨ Y d = true → charge d = true) :
    2 * evacuationDistance (x.val-K) P Q +
      (lead ++ left ++ (x,dst) :: (right ++ trail)).countP (fun m => Y m.1) ≤
      (lead ++ left ++ (x,dst) :: (right ++ trail)).countP (fun m => charge m.1) := by
  have ⟨hout,hback⟩ := peg_reuse_two_evacuations x P Q dst K _ left right legal uses atLeft atRight
  have count := disjoint_charges (p := p) x Y charge separate covers
  have hl := count left
  have hr := count right
  have hlead := count lead
  have htrail := count trail
  have pivot : Y x = false := by cases he : Y x <;> first | rfl | have := separate x he; omega
  simp only [List.countP_append,List.countP_cons,pivot,Bool.false_eq_true,ite_false]
  split <;> omega

/-- The specialization charging all moves, for a projected board. -/
theorem peg_reuse_budget (x : Fin n) (P Q dst : Fin p) (K : Nat)
    (c : Board n p) (lead left right trail : List (Move n p))
    (legal : LegalPath (run c lead) (left ++ (x,dst) :: right))
    (uses : (run (run c lead) left x = P ∧ dst = Q) ∨
            (run (run c lead) left x = Q ∧ dst = P))
    (atLeft : outsideBelow x P (run c lead) ≤ K)
    (atRight : outsideBelow x P (run (run c lead) (left ++ (x,dst) :: right)) ≤ K)
    (Y : Fin n → Bool) (separate : ∀ d, Y d = true → x < d) :
    2 * evacuationDistance (x.val-K) P Q +
      (lead ++ left ++ (x,dst) :: (right ++ trail)).countP (fun m => Y m.1) ≤
      (lead ++ left ++ (x,dst) :: (right ++ trail)).length := by
  simpa using peg_reuse_charged x P Q dst K c lead left right trail legal uses atLeft atRight
    Y (fun _ => true) separate (fun _ _ => rfl)

/-- A nonempty set of moves by a disk has a first occurrence, even if there
are later visits to the same peg. -/
theorem first_disk_move (b : Fin n) (ms : List (Move n p)) (visits : ∃ m ∈ ms, m.1 = b) :
    ∃ pre dst post, ms = pre ++ (b, dst) :: post ∧ ∀ m ∈ pre, m.1 ≠ b := by
  induction ms with
  | nil => simp at visits
  | cons m ms ih =>
    by_cases moves : m.1 = b
    · exact ⟨[], m.2, ms, by cases m; simp_all, by simp⟩
    · obtain ⟨a, ha, hd⟩ := visits
      rcases List.mem_cons.mp ha with h | h
      · exact False.elim (moves (h ▸ hd))
      · obtain ⟨pre, dst, post, eq, fixed⟩ := ih ⟨a, h, hd⟩
        refine ⟨m :: pre, dst, post, by simp [eq], ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | h
        · exact moves
        · exact fixed a h

theorem first_departure_charged (b : Fin n) (src : Fin p) (ms : List (Move n p))
    (legal : LegalPath (fun _ => src) ms) (visits : ∃ m ∈ ms, m.1 = b)
    (charge : Fin n → Bool) (selected : ∀ d, d ≤ b → charge d = true) :
    ∃ Q l, src ≠ Q ∧ EvacuationLength b.val src Q l ∧ l + 1 ≤ ms.countP (fun m => charge m.1) := by
  obtain ⟨pre, dst, post, rfl, fixed⟩ := first_disk_move b ms visits
  have ⟨hp, ht⟩ := (legalPath_append ..).mp legal
  have hm := ht.1
  have still := run_stationary (fun _ => src) b pre fixed
  have ⟨replay, hl, he, cost⟩ := project_selected (belowIndex b) (fun _ _ h => h)
    charge (fun i => selected _ (Nat.le_of_lt i.isLt)) _ pre hp
  have feasible : EvacuationLength b.val src dst replay.length := by
    refine ⟨replay, hl, ?_, rfl⟩
    change Evacuated _ (run ((fun _ => src) ∘ belowIndex b) replay)
    rw [he]
    intro i
    simpa [Function.comp_apply, still] using hm.2 (belowIndex b i) i.isLt
  refine ⟨dst, replay.length, by simpa [still] using hm.1, feasible, ?_⟩
  simp only [List.countP_append,List.countP_cons,selected b (Fin.le_refl b),ite_true]
  omega



/-- Prefix estimate behind (7). Starting at a complete tower, cut at a
landing of b on P. Retain any increasing set of smaller disks. An actual
preparation from their marked board to the P-tower is included in the cost.
The landing may itself be b's first move. -/
theorem landing_prefix_charged (b : Fin n) (src P : Fin p)
    (pre post : List (Move n p)) (f : Fin h → Fin n)
    (order : ∀ i j, i < j → f i < f j) (small : ∀ i, f i < b)
    (legal : LegalPath (fun _ => src) (pre ++ (b,P) :: post))
    (prep : List (Move h p))
    (prepLegal : LegalPath (run (fun _ => src) (pre ++ (b,P) :: post) ∘ f) prep)
    (prepared : run (run (fun _ => src) (pre ++ (b,P) :: post) ∘ f) prep = fun _ => P)
    (charge : Fin n → Bool) (covers : ∀ d, d ≤ b → charge d = true) :
    ∃ Q l₁ l₂, src ≠ Q ∧ P ≠ run (fun _ => src) pre b ∧
      EvacuationLength b.val src Q l₁ ∧ EvacuationLength h P (run (fun _ => src) pre b) l₂ ∧
      l₁ + 1 + l₂ ≤ (pre ++ (b,P) :: post).countP (fun m => charge m.1) + prep.length := by
  let before := run (fun _ => src) pre
  let after := place before b P
  have ⟨hp, hr⟩ := (legalPath_append ..).mp legal
  have hm : Legal before (b,P) := hr.1
  have endsAtLanding : LegalPath (fun _ => src) (pre ++ [(b,P)]) :=
    (legalPath_append ..).mpr ⟨hp, hm, True.intro⟩
  obtain ⟨Q, l₁, hQ, feasibleFirst, first⟩ := first_departure_charged b src _ endsAtLanding
    ⟨(b,P), List.mem_append_right _ (by simp), rfl⟩ charge covers
  obtain ⟨replay, hl, he, cost⟩ := project_selected f order charge (fun i => covers _ (Nat.le_of_lt (small i)))
    after post hr.2
  have join : run (after ∘ f) replay = run (fun _ => src) (pre ++ (b,P) :: post) ∘ f := by
    simpa only [run_append, run, after, before] using he
  have path := (legalPath_append (after ∘ f) replay prep).mpr ⟨hl, join ▸ prepLegal⟩
  obtain ⟨back, hb, hrestored, nback⟩ := path_backwards _ _ path
  have start : run (after ∘ f) (replay ++ prep) = fun _ => P := by
    simpa only [run_append, join] using prepared
  rw [start] at hb hrestored
  have feasible : EvacuationLength h P (before b) back.length := by
    refine ⟨back, hb, ?_, rfl⟩
    rw [hrestored]
    intro i
    have ne : f i ≠ b := by have := small i; omega
    simpa [after, Function.comp_apply, place, ne] using (hm.2 (f i) (small i)).symm
  refine ⟨Q, l₁, back.length, hQ, Ne.symm hm.1, feasibleFirst, feasible, ?_⟩
  simp only [List.length_append,List.countP_append,List.countP_cons,List.countP_nil,covers b (Fin.le_refl b),ite_true] at nback first ⊢
  omega


/-- Full path length on a projected board. -/
theorem landing_prefix_evacuations (b : Fin n) (src P : Fin p)
    (pre post : List (Move n p)) (f : Fin h → Fin n)
    (order : ∀ i j, i < j → f i < f j) (small : ∀ i, f i < b)
    (legal : LegalPath (fun _ => src) (pre ++ (b,P) :: post))
    (prep : List (Move h p))
    (prepLegal : LegalPath (run (fun _ => src) (pre ++ (b,P) :: post) ∘ f) prep)
    (prepared : run (run (fun _ => src) (pre ++ (b,P) :: post) ∘ f) prep = fun _ => P) :
    ∃ Q l₁ l₂, src ≠ Q ∧ P ≠ run (fun _ => src) pre b ∧
      EvacuationLength b.val src Q l₁ ∧ EvacuationLength h P (run (fun _ => src) pre b) l₂ ∧
      l₁ + 1 + l₂ ≤ (pre ++ (b,P) :: post).length + prep.length := by
  simpa using landing_prefix_charged b src P pre post f order small legal prep prepLegal prepared
    (fun _ => true) (fun _ _ => rfl)

/-! Relating the two-peg evacuation to a complete transfer of one more disk. -/

def withBase (c : Board n p) (base : Fin p) : Board (n+1) p :=
  Fin.lastCases (motive := fun _ => Fin p) base c

private theorem base_const (P : Fin p) :
    withBase (n := n) (fun _ => P) P = fun _ => P := by
  funext i
  exact Fin.lastCases (by simp [withBase]) (fun j => by simp [withBase]) i

theorem lift_over_base (c : Board n p) (base : Fin p) (ms : List (Move n p))
    (legal : LegalPath c ms) :
    ∃ lifted, LegalPath (withBase c base) lifted ∧
      run (withBase c base) lifted = withBase (run c ms) base ∧ lifted.length = ms.length := by
  induction ms generalizing c with
  | nil => exact ⟨[], True.intro, rfl, rfl⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    have ⟨step, tail⟩ := legal
    have update : place (withBase c base) d.castSucc dst = withBase (place c d dst) base := by
      funext i
      apply Fin.lastCases (motive := fun i =>
        place (withBase c base) d.castSucc dst i = withBase (place c d dst) base i) _ _ i
      · have ne : Fin.last n ≠ d.castSucc := by have := Fin.castSucc_lt_last d; omega
        simp [place, withBase, ne]
      · intro j; simp [place, withBase, Fin.castSucc_inj]
    have canMove : Legal (withBase c base) (d.castSucc, dst) := by
      refine ⟨by simpa [withBase] using step.1, ?_⟩
      intro i hi
      change i < d.castSucc at hi
      have small : i.val < n := Nat.lt_trans hi d.isLt
      let j : Fin n := ⟨i.val, small⟩
      have eq : i = j.castSucc := Fin.ext rfl
      have hj : j < d := hi
      simpa [eq, withBase] using step.2 j hj
    obtain ⟨rest, hl, he, hc⟩ := ih _ tail
    rw [← update] at hl he
    exact ⟨(d.castSucc, dst) :: rest, ⟨canMove, hl⟩, he, by simp [hc]⟩

theorem rename_pegs (σ : Fin p → Fin p) (inj : ∀ a b, σ a = σ b → a = b)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ mapped, LegalPath (σ ∘ c) mapped ∧ run (σ ∘ c) mapped = σ ∘ run c ms ∧
      mapped.length = ms.length := by
  have preserves {a b} (h : a ≠ b) : σ a ≠ σ b := fun e => h (inj a b e)
  induction ms generalizing c with
  | nil => exact ⟨[], True.intro, rfl, rfl⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    have ⟨step, tail⟩ := legal
    have move : Legal (σ ∘ c) (d, σ dst) :=
      ⟨preserves step.1, fun i hi => ⟨preserves (step.2 i hi).1, preserves (step.2 i hi).2⟩⟩
    have update : place (σ ∘ c) d (σ dst) = σ ∘ place c d dst := by
      funext i
      by_cases hd : i = d <;> simp [Function.comp_apply, place, hd]
    obtain ⟨rest, hl, he, hc⟩ := ih _ tail
    rw [← update] at hl he
    exact ⟨(d,σ dst) :: rest, ⟨move, hl⟩, he, by simp [hc]⟩

/-- Any evacuation of length l gives a legal complete transfer of h+1 disks
in exactly 2*l+1 moves. This is the direction needed to invoke the smaller
complete towers in the least-counterexample induction. -/
theorem tower_from_evacuation {P Q : Fin p} (distinct : P ≠ Q) {l : Nat}
    (feasible : EvacuationLength h P Q l) :
    ∃ ms : List (Move (h+1) p), LegalPath (fun _ => P) ms ∧
      run (fun _ => P) ms = (fun _ => Q) ∧ ms.length = 2*l+1 := by
  obtain ⟨out, legal, empty, lengthEq⟩ := feasible
  let start : Board h p := fun _ => P
  let cleared := run start out
  let swap := fun a : Fin p => if a = P then Q else if a = Q then P else a
  have twice (a : Fin p) : swap (swap a) = a := by
    by_cases hp : a = P <;> by_cases hq : a = Q <;> simp_all [swap, Ne.symm distinct]
  have inj (a b : Fin p) (e : swap a = swap b) : a = b := by
    simpa only [twice] using congrArg swap e
  have stable : swap ∘ cleared = cleared := by
    funext i
    have ⟨u, v⟩ := empty i
    change cleared i ≠ P at u
    change cleared i ≠ Q at v
    simp [Function.comp_apply, swap, u, v]
  obtain ⟨back, hb, he, nb⟩ := path_backwards start out legal
  obtain ⟨ret, hr, er, nr⟩ := rename_pegs swap inj cleared back hb
  rw [stable] at hr er
  have endRet : run cleared ret = fun _ => Q := by
    change run cleared back = start at he
    simpa [he, start, Function.comp_def, swap] using er
  obtain ⟨first, hfirst, efirst, nfirst⟩ := lift_over_base start P out legal
  obtain ⟨last, hlast, elast, nlast⟩ := lift_over_base cleared Q ret hr
  rw [endRet, base_const] at elast
  change run (withBase start P) first = withBase cleared P at efirst
  have starts : withBase start P = fun _ => P := base_const P
  rw [starts] at hfirst efirst
  let big := Fin.last h
  have pivot : Legal (withBase cleared P) (big,Q) := by
    refine ⟨by simpa [withBase, big] using distinct, ?_⟩
    intro i hi
    change i < Fin.last h at hi
    let j : Fin h := ⟨i.val, hi⟩
    have eq : i = j.castSucc := Fin.ext rfl
    simpa [eq, withBase, big] using (show cleared j ≠ P ∧ cleared j ≠ Q from empty j)
  have switched : place (withBase cleared P) big Q = withBase cleared Q := by
    funext i
    apply Fin.lastCases (motive := fun i =>
      place (withBase cleared P) big Q i = withBase cleared Q i) _ _ i
    · simp [big, withBase, place]
    · intro j
      have ne : j.castSucc ≠ big := by have := Fin.castSucc_lt_last j; dsimp [big]; omega
      simp [place, withBase, ne]
  refine ⟨first ++ (big,Q) :: last, (legalPath_append ..).mpr ⟨hfirst, ?_⟩, ?_, ?_⟩
  · rw [efirst]
    exact ⟨pivot, switched ▸ hlast⟩
  · simpa only [run_append, efirst, run, switched] using elast
  · simp only [List.length_append, List.length_cons]
    omega

/-- Lower bound for a complete transfer between any two distinct pegs. -/
def TowerLowerBound (n p H : Nat) : Prop :=
  ∀ (P Q : Fin p), P ≠ Q → ∀ ms : List (Move n p), LegalPath (fun _ => P) ms →
    run (fun _ => P) ms = (fun _ => Q) → H ≤ ms.length

theorem tower_bound_at_evacuation {P Q : Fin p} {l H : Nat} (distinct : P ≠ Q)
    (feasible : EvacuationLength h P Q l) (lower : TowerLowerBound (h+1) p H) :
    H ≤ 2*l + 1 := by
  obtain ⟨ms, legal, reached, len⟩ := tower_from_evacuation distinct feasible
  simpa [len] using lower P Q distinct ms legal reached

private theorem shortest_of_evacuation {A X : Fin p} {l : Nat} (path : EvacuationLength n A X l) :
    ∃ ms : List (Move n p), Shortest (fun q => q ≠ A ∧ q ≠ X) (fun _ => A) ms ∧ ms.length ≤ l := by
  obtain ⟨⟨ms,legal,finish,len⟩,best⟩ := evacuationDistance_spec path
  refine ⟨ms,⟨legal,finish,fun xs hx ex => ?_⟩,by omega⟩
  have feasible : EvacuationLength n A X xs.length := ⟨xs,hx,ex,rfl⟩
  rw [len]; exact (evacuationDistance_spec feasible).2

/-- A short transfer forces a short *shortest* evacuation. Cut at the
first move of the largest disk. The reverse of the remaining path starts
at the destination tower and must move that disk at least once. The two
resulting evacuation lengths sum to at most the transfer length minus one. -/
theorem short_evacuation_of_tower_failure {H : Nat} (failure : ¬ TowerLowerBound (n+1) p H) :
    ∃ (A X : Fin p) (ms : List (Move n p)), A ≠ X ∧
      Shortest (fun q => q ≠ A ∧ q ≠ X) (fun _ => A) ms ∧ 2*ms.length+1 < H := by
  classical
  simp only [TowerLowerBound,Classical.not_forall,Nat.not_le] at failure
  obtain ⟨src,dst,ne,ms,legal,endEq,short⟩ := failure
  let b := Fin.last n
  have moved (peg : Fin p) (xs : List (Move (n+1) p)) (diff : run (fun _ => peg) xs b ≠ peg) :
      ∃ m ∈ xs, m.1=b := by
    by_cases h : ∃ m ∈ xs, m.1=b
    · exact h
    · exact False.elim (diff (run_stationary _ b xs (fun m hm eq => h ⟨m,hm,eq⟩)))
  obtain ⟨front,tgt,tail,rfl,fixed⟩ := first_disk_move b ms (moved src ms (by rw [endEq]; exact ne.symm))
  obtain ⟨hl,hr⟩ := (legalPath_append ..).mp legal
  have first := (legalPath_append (fun _ => src) front [(b,tgt)]).mpr ⟨hl,hr.1,True.intro⟩
  obtain ⟨q₁,l₁,ne₁,path₁,cost₁⟩ := first_departure_charged b src _ first
    ⟨_,List.mem_append_right _ (List.mem_cons_self (a := (b,tgt))),rfl⟩ (fun _ => true) (fun _ _ => rfl)
  obtain ⟨back,hb,restore,nb⟩ := path_backwards _ _ hr
  rw [run_append] at endEq
  rw [endEq] at hb restore
  have diff : run (fun _ => dst) back b ≠ dst := by rw [restore,run_stationary _ b front fixed]; exact ne
  obtain ⟨q₂,l₂,ne₂,path₂,cost₂⟩ := first_departure_charged b dst _ hb (moved dst back diff)
    (fun _ => true) (fun _ _ => rfl)
  simp at cost₁ cost₂ nb short
  by_cases left : l₁ ≤ l₂
  · obtain ⟨out,best,len⟩ := shortest_of_evacuation path₁
    exact ⟨src,q₁,out,ne₁,best,by omega⟩
  · obtain ⟨out,best,len⟩ := shortest_of_evacuation path₂
    exact ⟨dst,q₂,out,ne₂,best,by omega⟩

def throughBoard (x : Fin n) (c : Board n p) : Board (x.val+1) p :=
  fun i => c ⟨i.val, Nat.lt_of_lt_of_le i.isLt x.isLt⟩

private def padded (n : Nat) (c : Board h p) (P : Fin p) : Board n p :=
  fun i => if hi : i.val < h then c ⟨i.val, hi⟩ else P

private theorem lift_padded (c : Board h p) (P : Fin p) (ms : List (Move h p))
    (legal : LegalPath c ms) (hn : h ≤ n) :
    ∃ lifted, LegalPath (padded n c P) lifted ∧
      run (padded n c P) lifted = padded n (run c ms) P ∧ lifted.length = ms.length := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction extra with
  | zero =>
    have same (a : Board h p) : padded h a P = a := by funext i; simp [padded, i.isLt]
    exact ⟨ms, by simpa [same] using legal, by simp [same], rfl⟩
  | succ k ih =>
    have grow (a : Board h p) : padded (h+k+1) a P = withBase (padded (h+k) a P) P := by
      funext i
      apply Fin.lastCases (motive := fun i =>
        padded (h+k+1) a P i = withBase (padded (h+k) a P) P i) _ _ i
      · simp [padded, withBase, show ¬ h+k < h by omega]
      · intro j; simp [padded, withBase]
    obtain ⟨small, hl, he, hc⟩ := ih (by omega)
    obtain ⟨big, hb, endBig, nbig⟩ := lift_over_base _ P small hl
    refine ⟨big, ?_, ?_, nbig.trans hc⟩
    · change LegalPath (padded (h+k+1) c P) big
      rwa [grow]
    · change run (padded (h+k+1) c P) big = padded (h+k+1) (run c ms) P
      simpa only [grow, he] using endBig

/-- At τ₀ the tracked set Y contains exactly the disks strictly between x
and b that are off P. Disk b itself is removed in the initial segment evacuation. -/
def largerOutside (x b : Fin n) (P : Fin p) (mark : Board n p) (i : Fin n) : Bool :=
  decide (x < i ∧ i < b ∧ mark i ≠ P)

def countBelow (b : Fin n) (Y : Fin n → Bool) :=
  (List.finRange b.val).countP (Y ∘ belowIndex b)

/-- Delete b and Y. A preparation given only on disks 0,…,x still completes
the retained tower without increasing its cost, since the other retained
disks are already on P. -/
theorem prepare_retained (x b : Fin n) (P : Fin p) (mark : Board n p)
    (prep : List (Move (x.val+1) p))
    (legal : LegalPath (throughBoard x mark) prep)
    (prepared : run (throughBoard x mark) prep = fun _ => P) :
    let Y := largerOutside x b P mark
    ∃ (f : Fin (b.val-countBelow b Y) → Fin n) (short : List (Move (b.val-countBelow b Y) p)),
      (∀ i j, i < j → f i < f j) ∧ (∀ i, f i < b) ∧ LegalPath (mark ∘ f) short ∧
      run (mark ∘ f) short = (fun _ => P) ∧ short.length ≤ prep.length := by
  let Y := largerOutside x b P mark
  let keep := fun i => !(Y i)
  have partition := List.length_eq_countP_add_countP (Y ∘ belowIndex b) (l := List.finRange b.val)
  have total : b.val = countBelow b Y + ((List.finRange b.val).filter (keep ∘ belowIndex b)).length := by
    simpa [countBelow, keep, Function.comp_def, List.countP_eq_length_filter] using partition
  obtain ⟨f, order, small, kept⟩ := choose_below b keep (b.val-countBelow b Y) (by omega)
  obtain ⟨lifted, hl, he, hc⟩ := lift_padded (throughBoard x mark) P prep legal x.isLt
  obtain ⟨short, hs, es, ns⟩ := project_selected f order (fun _ => true) (fun _ => rfl) _ _ hl
  have agree : padded n (throughBoard x mark) P ∘ f = mark ∘ f := by
    funext i
    by_cases hi : (f i).val < x.val+1
    · simp [Function.comp_apply, padded, hi, throughBoard]
    · have hg : x < f i := by omega
      have atP : mark (f i) = P := by
        have hk := kept i
        simpa [keep, Y, largerOutside, hg, small i] using hk
      simp [Function.comp_apply, padded, hi, atP]
  rw [agree] at hs es
  refine ⟨f, short, order, small, hs, ?_, ?_⟩
  · rw [es, he, prepared]
    funext i
    simp [Function.comp_apply, padded]
  · simpa [hc] using ns

/-- Prefix estimate (7), charging only the selected disk ranks. -/
theorem marked_prefix_cost_charged (b x : Fin n) (src P : Fin p) (W R : Nat)
    (pre post : List (Move n p)) (prefixLegal : LegalPath (fun _ => src) (pre ++ (b,P) :: post))
    (mark : Board n p) (atMark : mark = run (fun _ => src) (pre ++ (b,P) :: post))
    (prep : List (Move (x.val+1) p)) (prepLegal : LegalPath (throughBoard x mark) prep)
    (prepared : run (throughBoard x mark) prep = fun _ => P)
    (lowerW : TowerLowerBound (b.val+1) p W)
    (lowerR : TowerLowerBound (b.val-countBelow b (largerOutside x b P mark)+1) p R)
    (charge : Fin n → Bool) (covers : ∀ d, d ≤ b → charge d = true) :
    W+R ≤ 2*((pre ++ (b,P) :: post).countP (fun m => charge m.1)+prep.length) := by
  obtain ⟨f,short,order,small,hl,he,hc⟩ := prepare_retained x b P mark prep prepLegal prepared
  obtain ⟨S,l₁,l₂,hS,hP,evac₁,evac₂,prefixCost⟩ :=
    landing_prefix_charged b src P pre post f order small prefixLegal short (atMark ▸ hl) (atMark ▸ he) charge covers
  have first := tower_bound_at_evacuation hS evac₁ lowerW
  have last := tower_bound_at_evacuation hP evac₂ lowerR
  omega

/-- Equation (8) on the full board with only small-disk moves in the budget. -/
theorem marked_interval_charged (b x : Fin n) (src P Q dst : Fin p) (K W R d : Nat)
    (pre post lead left right trail : List (Move n p))
    (prefixLegal : LegalPath (fun _ => src) (pre ++ (b,P) :: post))
    (mark : Board n p) (atMark : mark = run (fun _ => src) (pre ++ (b,P) :: post))
    (prep : List (Move (x.val+1) p)) (prepLegal : LegalPath (throughBoard x mark) prep)
    (prepared : run (throughBoard x mark) prep = fun _ => P)
    (windowLegal : LegalPath (run mark lead) (left ++ (x,dst) :: right))
    (uses : (run (run mark lead) left x = P ∧ dst = Q) ∨
            (run (run mark lead) left x = Q ∧ dst = P))
    (atLeft : outsideBelow x P (run mark lead) ≤ K)
    (atRight : outsideBelow x P (run (run mark lead) (left ++ (x,dst) :: right)) ≤ K)
    (lowerW : TowerLowerBound (b.val+1) p W)
    (lowerR : TowerLowerBound (b.val-countBelow b (largerOutside x b P mark)+1) p R)
    (charge : Fin n → Bool) (covers : ∀ d, d ≤ b → charge d = true)
    (below : ∀ d, d < x → charge d = true)
    (budget : (pre ++ (b,P) :: post).countP (fun m => charge m.1) +
      (lead ++ left ++ (x,dst) :: (right ++ trail)).countP (fun m => charge m.1) + d ≤ W) :
    2 * (lead ++ left ++ (x,dst) :: (right ++ trail)).countP (fun m => largerOutside x b P mark m.1) +
      2*d + R + 4*evacuationDistance (x.val-K) P Q ≤ W + 2*prep.length := by
  have prior := marked_prefix_cost_charged b x src P W R pre post prefixLegal mark atMark
    prep prepLegal prepared lowerW lowerR charge covers
  have window := peg_reuse_charged x P Q dst K mark lead left right trail windowLegal uses atLeft atRight
    (largerOutside x b P mark) charge (fun _ hi => (of_decide_eq_true hi).1)
    (fun d h => h.elim (below d) (fun mem => covers d (Nat.le_of_lt (of_decide_eq_true mem).2.1)))
  omega

/-- The integer form of (8) for a reused peg. The prepared initial segment ends at τ₀.
The marked interval begins there, with lead and trail allowed on either side
of the two nearest marks. W and R are lower bounds on the two smaller complete
towers in (7). Any unused small-move budget after τ₁ is allowed.

Writing M for the Y-moves, e for the evacuation distance, and B for
prep.length, the conclusion is 2*M + 2*d + R + 4*e ≤ W + 2*B.
Equivalently M ≤ (W-R)/2 - d + (B-2*e), with signed arithmetic. -/
theorem marked_interval_cancellation (b x : Fin n) (src P Q dst : Fin p) (K W R d : Nat)
    (pre post lead left right trail : List (Move n p))
    (prefixLegal : LegalPath (fun _ => src) (pre ++ (b,P) :: post))
    (mark : Board n p) (atMark : mark = run (fun _ => src) (pre ++ (b,P) :: post))
    (prep : List (Move (x.val+1) p)) (prepLegal : LegalPath (throughBoard x mark) prep)
    (prepared : run (throughBoard x mark) prep = fun _ => P)
    (windowLegal : LegalPath (run mark lead) (left ++ (x,dst) :: right))
    (uses : (run (run mark lead) left x = P ∧ dst = Q) ∨
            (run (run mark lead) left x = Q ∧ dst = P))
    (atLeft : outsideBelow x P (run mark lead) ≤ K)
    (atRight : outsideBelow x P (run (run mark lead) (left ++ (x,dst) :: right)) ≤ K)
    (lowerW : TowerLowerBound (b.val+1) p W)
    (lowerR : TowerLowerBound (b.val-countBelow b (largerOutside x b P mark)+1) p R)
    (budget : (pre ++ (b,P) :: post).length +
      (lead ++ left ++ (x,dst) :: (right ++ trail)).length + d ≤ W) :
    2 * (lead ++ left ++ (x,dst) :: (right ++ trail)).countP (fun m => largerOutside x b P mark m.1) +
      2*d + R + 4*evacuationDistance (x.val-K) P Q ≤ W + 2*prep.length := by
  simpa using marked_interval_charged b x src P Q dst K W R d pre post lead left right trail
    prefixLegal mark atMark prep prepLegal prepared windowLegal uses atLeft atRight lowerW lowerR
    (fun _ => true) (fun _ _ => rfl) (fun _ _ => rfl) (by simpa using budget)

/-- Equation (8) on the full board when there is no reuse. -/
theorem marked_without_reuse_charged (b : Fin n) (src P : Fin p) (W R d : Nat)
    (pre post window : List (Move n p))
    (legal : LegalPath (fun _ => src) (pre ++ (b,P) :: post))
    (mark : Board n p) (atMark : mark = run (fun _ => src) (pre ++ (b,P) :: post))
    (lowerW : TowerLowerBound (b.val+1) p W)
    (lowerR : TowerLowerBound (b.val-outsideBelow b P mark+1) p R)
    (charge : Fin n → Bool) (covers : ∀ d, d ≤ b → charge d = true)
    (budget : (pre ++ (b,P) :: post).countP (fun m => charge m.1) + window.countP (fun m => charge m.1) + d ≤ W) :
    2 * window.countP (fun m => decide (m.1 < b ∧ mark m.1 ≠ P)) + 2*d + R ≤ W := by
  obtain ⟨f, order, small, onPeg⟩ := choose_on_peg b P mark (outsideBelow b P mark) (Nat.le_refl _)
  have gathered : run (mark ∘ f) [] = (fun _ => P) := funext onPeg
  obtain ⟨S, l₁, l₂, hS, hP, evac₁, evac₂, prefixCost⟩ :=
    landing_prefix_charged b src P pre post f order small legal [] True.intro (atMark ▸ gathered) charge covers
  have first := tower_bound_at_evacuation hS evac₁ lowerW
  have last := tower_bound_at_evacuation hP evac₂ lowerR
  have counted := List.countP_mono_left (l := window) (p := fun m : Move n p => decide (m.1 < b ∧ mark m.1 ≠ P))
    (q := fun m => charge m.1) (fun m _ h => covers _ (Nat.le_of_lt (of_decide_eq_true h).1))
  simp only [List.length_nil, Nat.add_zero] at prefixCost
  omega

/-- The x=-1 branch of (8). At the mark, removing the disks off P leaves
a complete tower on P, so the preparation is empty. Bounding later tracked
moves by the length of the whole interval already suffices. -/
theorem marked_interval_without_reuse (b : Fin n) (src P : Fin p) (W R d : Nat)
    (pre post window : List (Move n p))
    (legal : LegalPath (fun _ => src) (pre ++ (b,P) :: post))
    (mark : Board n p) (atMark : mark = run (fun _ => src) (pre ++ (b,P) :: post))
    (lowerW : TowerLowerBound (b.val+1) p W)
    (lowerR : TowerLowerBound (b.val-outsideBelow b P mark+1) p R)
    (budget : (pre ++ (b,P) :: post).length + window.length + d ≤ W) :
    2 * window.countP (fun m => decide (m.1 < b ∧ mark m.1 ≠ P)) + 2*d + R ≤ W := by
  simpa using marked_without_reuse_charged b src P W R d pre post window legal mark atMark lowerW lowerR
    (fun _ => true) (fun _ _ => rfl) (by simpa using budget)

end Hanoi

end ModHanoiRoundTrip

section ModHanoiTracking

/-! Tracking selected disks on the pegs other than P. The four-peg
instance gives (9) of five-peg-finite-reduction.md. -/
namespace Hanoi

variable {n p j k : Nat}

/-- Number of actual moves by the listed disks. -/
def movesOf (ds : List (Fin n)) (ms : List (Move n p)) :=
  ms.countP (fun m => decide (m.1 ∈ ds))

theorem movesOf_append (ds : List (Fin n)) (xs ys : List (Move n p)) :
    movesOf ds (xs ++ ys) = movesOf ds xs + movesOf ds ys := List.countP_append

private def weightSum {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => w a + weightSum w as

private theorem weight_append {α : Type} (w : α → Nat) (a b : List α) :
    weightSum w (a ++ b) = weightSum w a + weightSum w b := by
  induction a with
  | nil => simp [weightSum]
  | cons x a ih => simp [weightSum, ih, Nat.add_assoc]

private theorem weight_perm {α : Type} (w : α → Nat) {a b : List α} (h : a.Perm b) :
    weightSum w a = weightSum w b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [weightSum, ih]
  | swap => simp [weightSum, Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem cross_weights {α : Type} (w : α → Nat) (a b : List α)
    (order : ∀ i ∈ a, ∀ t ∈ b, w i ≤ w t) :
    b.length * weightSum w a ≤ a.length * weightSum w b := by
  have row (i : α) (l : List α) (h : ∀ t ∈ l, w i ≤ w t) : l.length*w i ≤ weightSum w l := by
    induction l with
    | nil => simp [weightSum]
    | cons t l ih =>
      have := ih (fun t ht => h t (by simp [ht]))
      have := h t (by simp)
      simp [weightSum, Nat.succ_mul]; omega
  induction a with
  | nil => simp [weightSum]
  | cons i a ih =>
    have hi := row i b (order i (by simp))
    have ha := ih (fun t ht => order t (by simp [ht]))
    simp only [List.length_cons, weightSum, Nat.mul_add, Nat.succ_mul]
    omega

private theorem weight_counts_moves (ms : List (Move n p)) (ds : List (Fin n)) (nodup : ds.Nodup) :
    weightSum (fun d => movesOf [d] ms) ds = movesOf ds ms := by
  induction ds with
  | nil => simp [movesOf, weightSum]
  | cons d ds ih =>
    have ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    rw [weightSum, ih tail]
    clear ih
    induction ms with
    | nil => rfl
    | cons m ms im =>
      simp only [movesOf, List.countP_cons] at im ⊢
      by_cases hd : m.1 = d <;> by_cases ht : m.1 ∈ ds <;>
        simp_all [List.mem_cons] <;> omega

/-- Move counts add across disjoint disk ranks. -/
theorem movesOf_cons (ms : List (Move n p)) (d : Fin n) (ds : List (Fin n))
    (distinct : (d::ds).Nodup) : movesOf (d::ds) ms = movesOf [d] ms + movesOf ds ms := by
  rw [←weight_counts_moves ms _ distinct,←weight_counts_moves ms ds (List.nodup_cons.mp distinct).2]
  rfl

private theorem sorted_by {α : Type} (w : α → Nat) (ds : List α) :
    (ds.mergeSort (fun a b => decide (w a ≤ w b))).Pairwise (fun a b => w a ≤ w b) := by
  apply List.Pairwise.imp (fun h => of_decide_eq_true h)
  apply List.pairwise_mergeSort
  · intro a b c h₁ h₂
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂))
  · intro a b; rcases Nat.le_total (w a) (w b) with h | h <;> simp [h]

/-- Select by move count, then restore disk-size order for the legal replay.
The average bound is cross-multiplied, including ties and both empty cases. -/
theorem least_moved_disks (Y : List (Fin n)) (nodup : Y.Nodup) (ms : List (Move n p))
    (j : Nat) (hj : j ≤ Y.length) :
    ∃ ds : List (Fin n), ds.length = j ∧ ds.Pairwise (· < ·) ∧
      (∀ d ∈ ds, d ∈ Y) ∧ Y.length * movesOf ds ms ≤ j * movesOf Y ms := by
  let w := fun d => movesOf [d] ms
  let ranked := Y.mergeSort (fun a b => decide (w a ≤ w b))
  let cheap := ranked.take j
  let rest := ranked.drop j
  let ds := cheap.mergeSort (fun a b : Fin n => decide (a.val ≤ b.val))
  have perm : ranked.Perm Y := List.mergeSort_perm ..
  have reorder : ds.Perm cheap := List.mergeSort_perm ..
  have decomp : cheap ++ rest = ranked := List.take_append_drop ..
  have hc : cheap.length = j := List.length_take_of_le (perm.length_eq ▸ hj)
  have unique : ds.Nodup := reorder.nodup_iff.mpr
    ((List.take_sublist j ranked).nodup (perm.nodup_iff.mpr nodup))
  have increasing : ds.Pairwise (· < ·) := ((sorted_by Fin.val cheap).and unique).imp
    (fun {a b} ⟨hab, hne⟩ => by omega)
  refine ⟨ds, reorder.length_eq.trans hc, increasing,
    fun _ hm => perm.mem_iff.mp (List.mem_of_mem_take (reorder.mem_iff.mp hm)), ?_⟩
  have cross := cross_weights w cheap rest
    (fun _ ha _ hb => (sorted_by w Y).rel_of_mem_take_of_mem_drop ha hb)
  have full : weightSum w cheap + weightSum w rest = movesOf Y ms := by
    rw [← weight_append, decomp, weight_perm w perm, weight_counts_moves _ _ nodup]
  have len : Y.length = j + rest.length := by
    rw [← perm.length_eq, ← decomp, List.length_append, hc]
  have picked : movesOf ds ms = weightSum w cheap :=
    (weight_counts_moves ms ds unique).symm.trans (weight_perm w reorder)
  rw [hc] at cross
  rw [picked, len, ← full, Nat.add_mul, Nat.mul_add]
  omega

/-- A legal path of cost at most the given budget, with both endpoints fixed. -/
def Reach (a b : Board n p) (budget : Nat) : Prop :=
  ∃ ms, LegalPath a ms ∧ run a ms = b ∧ ms.length ≤ budget

theorem Reach.refl (a : Board n p) : Reach a a 0 := ⟨[], True.intro, rfl, Nat.le_refl _⟩

theorem Reach.weaken {a b : Board n p} {l L : Nat} (r : Reach a b l) (le : l ≤ L) : Reach a b L := by
  obtain ⟨ms, hl, he, hc⟩ := r
  exact ⟨ms, hl, he, Nat.le_trans hc le⟩

theorem Reach.trans {a b c : Board n p} {s t : Nat}
    (u : Reach a b s) (v : Reach b c t) : Reach a c (s+t) := by
  obtain ⟨xs, hx, rfl, lx⟩ := u
  obtain ⟨ys, hy, he, ly⟩ := v
  exact ⟨xs ++ ys, (legalPath_append ..).mpr ⟨hx,hy⟩, by rwa [run_append],
    by simpa using Nat.add_le_add lx ly⟩

theorem Reach.back {a b : Board n p} {s : Nat} (r : Reach a b s) : Reach b a s := by
  obtain ⟨ms, hl, rfl, hc⟩ := r
  obtain ⟨back, hb, he, hlen⟩ := path_backwards _ _ hl
  exact ⟨back, hb, he, hlen ▸ hc⟩

/-- Pack small and large disk ranks into a single board, smallest first. -/
def joinRanks {α : Type} (lo : Fin j → α) (hi : Fin k → α) (i : Fin (j+k)) : α :=
  if h : i.val < j then lo ⟨i.val,h⟩ else hi ⟨i.val-j, by omega⟩

private theorem join_comp {α β : Type} (f : α → β) (a : Fin j → α) (b : Fin k → α) :
    f ∘ joinRanks a b = joinRanks (f ∘ a) (f ∘ b) := by
  funext i; simp only [Function.comp_apply, joinRanks]; split <;> rfl

private theorem join_const (P : Fin p) :
    joinRanks (j := j) (k := k) (fun _ => P) (fun _ => P) = (fun _ => P) := by
  funext i; simp [joinRanks]

private theorem join_index {α : Type} {a : Fin j → α} {b : Fin k → α}
    (i : Fin (j+k)) : (∃ t, joinRanks a b i = a t) ∨ (∃ t, joinRanks a b i = b t) := by
  unfold joinRanks; split
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩

/-- Relabel the pegs other than P in order. Its value on P is never used by a retained disk. -/
def omitPeg {k : Nat} (P a : Fin (k+2)) : Fin (k+1) :=
  if h : a.val < P.val then ⟨a.val, by have := P.isLt; omega⟩ else ⟨a.val-1, by have := a.isLt; omega⟩

theorem omit_inj {k : Nat} {P a b : Fin (k+2)} (ha : a ≠ P) (hb : b ≠ P)
    (e : omitPeg P a = omitPeg P b) : a = b := by
  have hv := congrArg Fin.val e
  unfold omitPeg at hv
  split at hv <;> split at hv <;> simp only at hv <;> omega

def EveryStep (T : Board n p → Move n p → Prop) (c : Board n p) : List (Move n p) → Prop
  | [] => True
  | (d,dst) :: ms => T c (d,dst) ∧ EveryStep T (place c d dst) ms

variable {sides : Nat}

private def view (P : Fin (sides+2)) (park : Fin (sides+1)) (slot : Fin j → Option (Fin n))
    (c : Board n (sides+2)) : Board j (sides+1) := fun i =>
  match slot i with
  | some d => omitPeg P (c d)
  | none => park

def OffPeg (P : Fin p) (ds : List (Fin n)) (c : Board n p) := ∀ d ∈ ds, c d ≠ P

private theorem at_start {A : Board n p → Prop} {c : Board n p} {ms : List (Move n p)}
    (h : Throughout A c ms) : A c := by cases ms with | nil => exact h | cons _ _ => exact h.1

/-- A slot either tracks a real disk or stays on a parking peg. Only tracked
moves are replayed. For a real move no parked smaller slot may block its ends. -/
private theorem replay_slots (P : Fin (sides+2)) (park : Fin (sides+1)) (slot : Fin j → Option (Fin n))
    (order : ∀ i t d e, i < t → slot i = some d → slot t = some e → d < e)
    (ds : List (Fin n)) (includes : ∀ i d, slot i = some d → d ∈ ds)
    (c : Board n (sides+2)) (ms : List (Move n (sides+2))) (legal : LegalPath c ms)
    (off : Throughout (OffPeg P ds) c ms)
    (free : EveryStep (fun b m => ∀ i t, i < t → slot i = none → slot t = some m.1 →
      park ≠ omitPeg P (b m.1) ∧ park ≠ omitPeg P m.2) c ms) :
    Reach (view P park slot c) (view P park slot (run c ms)) (movesOf ds ms) := by
  induction ms generalizing c with
  | nil => exact Reach.refl _
  | cons m ms ih =>
    obtain ⟨d,dst⟩ := m
    have ⟨step, tail⟩ := legal
    have ⟨before, after⟩ := off
    have rest := ih _ tail after free.2
    by_cases hit : ∃ i, slot i = some d
    · obtain ⟨t, ht⟩ := hit
      have member := includes t d ht
      have hdst : dst ≠ P := by simpa [place] using at_start after d member
      have update : view P park slot (place c d dst) = place (view P park slot c) t (omitPeg P dst) := by
        funext i
        by_cases same : i = t
        · subst i; simp [view, ht, place]
        · cases hs : slot i with
          | none => simp [view, place, same, hs]
          | some e =>
            have ne : e ≠ d := by
              by_cases less : i < t
              · have := order i t e d less hs ht; omega
              · have := order t i d e (by omega) ht hs; omega
            simp [view, hs, place, same, ne]
      have hm : Legal (view P park slot c) (t, omitPeg P dst) := by
        refine ⟨?_, ?_⟩
        · simpa [view, ht] using fun he => step.1 (omit_inj (before d member) hdst he)
        · intro i hi
          cases hs : slot i with
          | none => simpa [view, hs, ht] using free.1 i t hi hs ht
          | some e =>
            have ⟨u,v⟩ := step.2 e (order i t e d hi hs ht)
            have he := before e (includes i e hs)
            simpa [view, hs, ht] using And.intro
              (fun eq => u (omit_inj he (before d member) eq)) (fun eq => v (omit_inj he hdst eq))
      rw [update] at rest
      obtain ⟨xs, hl, he, count⟩ := rest
      exact ⟨(t, omitPeg P dst) :: xs, ⟨hm,hl⟩, he,
        by simpa [movesOf, List.countP_cons, member] using Nat.succ_le_succ count⟩
    · have update : view P park slot (place c d dst) = view P park slot c := by
        funext i
        cases hs : slot i with
        | none => simp [view, hs]
        | some e =>
          have ne : e ≠ d := fun eq => hit ⟨i, eq ▸ hs⟩
          simp [view, place, hs, ne]
      rw [update] at rest
      apply rest.weaken
      simp only [movesOf, List.countP_cons]; split <;> omega

private theorem throughout_mono {A B : Board n p → Prop} (imp : ∀ b, A b → B b)
    (c : Board n p) (ms : List (Move n p)) (h : Throughout A c ms) : Throughout B c ms := by
  induction ms generalizing c with
  | nil => exact imp c h
  | cons m ms ih => exact ⟨imp c h.1, ih _ h.2⟩

private theorem step_mono {S T : Board n p → Move n p → Prop} (imp : ∀ b m, S b m → T b m)
    (c : Board n p) (ms : List (Move n p)) (h : EveryStep S c ms) : EveryStep T c ms := by
  induction ms generalizing c with
  | nil => trivial
  | cons m ms ih => exact ⟨imp c m h.1, ih _ h.2⟩

private theorem steps_trivial {T : Board n p → Move n p → Prop} (all : ∀ c m, T c m)
    (c : Board n p) (ms : List (Move n p)) : EveryStep T c ms := by
  induction ms generalizing c with
  | nil => trivial
  | cons m ms ih => exact ⟨all c m, ih _⟩

def onRemaining (P : Fin (sides+2)) (ds : List (Fin n)) (c : Board n (sides+2)) : Board ds.length (sides+1) :=
  fun i => omitPeg P (c (ds.get i))

/-- Five-to-four-peg specialization. -/
abbrev onFour (P : Fin 5) (ds : List (Fin n)) (c : Board n 5) := onRemaining P ds c

private theorem rank_order (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (i t : Fin ds.length) (h : i < t) : ds.get i < ds.get t :=
  List.pairwise_iff_getElem.mp sorted _ _ i.isLt t.isLt h

/-- Delete the other disks and omit P throughout. Only moves of the
listed disks are charged and their endpoint boards are retained. -/
theorem replay_off_peg (P : Fin (sides+2)) (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (c : Board n (sides+2)) (ms : List (Move n (sides+2))) (legal : LegalPath c ms) (off : Throughout (OffPeg P ds) c ms) :
    Reach (onRemaining P ds c) (onRemaining P ds (run c ms)) (movesOf ds ms) := by
  exact replay_slots P 0 (some ∘ ds.get)
    (fun i t _ _ h u v => (Option.some.inj u) ▸ (Option.some.inj v) ▸ rank_order ds sorted i t h)
    ds (fun i _ h => (Option.some.inj h) ▸ List.get_mem ds i) c ms legal off
    (steps_trivial (fun _ _ _ _ _ no => by cases no) _ _)

private theorem joined_order (a b : List (Fin n)) (ha : a.Pairwise (· < ·))
    (hb : b.Pairwise (· < ·)) (cross : ∀ d ∈ a, ∀ e ∈ b, d < e)
    (i t : Fin (a.length+b.length)) (h : i < t) :
    joinRanks a.get b.get i < joinRanks a.get b.get t := by
  unfold joinRanks
  split <;> split
  · apply rank_order a ha; exact h
  · apply cross <;> exact List.get_mem ..
  · omega
  · apply rank_order b hb; change i.val-a.length < t.val-a.length; omega

private theorem moves_disjoint_append (a b : List (Fin n)) (disjoint : ∀ d ∈ a, d ∉ b)
    (ms : List (Move n p)) : movesOf (a++b) ms = movesOf a ms + movesOf b ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [movesOf, List.countP_cons] at ih ⊢
    by_cases ha : m.1 ∈ a <;> by_cases hb : m.1 ∈ b
    · exact False.elim (disjoint _ ha hb)
    all_goals simp [List.mem_append, ha, hb] at *; omega

/-- The middle interval replays off the omitted peg with its exact endpoint boards.
Only moves of the selected small disks and the specified large disks are charged. -/
theorem replay_middle (P : Fin (sides+2)) (small big : List (Fin n))
    (hs : small.Pairwise (· < ·)) (hb : big.Pairwise (· < ·))
    (cross : ∀ d ∈ small, ∀ e ∈ big, d < e)
    (c : Board n (sides+2)) (ms : List (Move n (sides+2))) (legal : LegalPath c ms)
    (off : Throughout (OffPeg P (small++big)) c ms) :
    Reach (joinRanks (onRemaining P small c) (onRemaining P big c))
      (joinRanks (onRemaining P small (run c ms)) (onRemaining P big (run c ms)))
      (movesOf small ms + movesOf big ms) := by
  let ids := joinRanks small.get big.get
  let slots := some ∘ ids
  have order i t d e (hit : i < t) (u : slots i = some d) (v : slots t = some e) : d < e := by
    exact (Option.some.inj u) ▸ (Option.some.inj v) ▸ joined_order _ _ hs hb cross i t hit
  have includes i d (h : slots i = some d) : d ∈ small++big := by
    rw [← Option.some.inj h]
    change joinRanks small.get big.get i ∈ small ++ big
    rcases join_index (a := small.get) (b := big.get) i with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht]; exact List.mem_append_left _ (List.get_mem small t)
    · rw [ht]; exact List.mem_append_right _ (List.get_mem big t)
  have reach := replay_slots P 0 slots order _ includes c ms legal off
    (steps_trivial (fun _ _ _ _ _ no => by cases no) _ _)
  have board (u : Board n (sides+2)) :
      view P 0 slots u = joinRanks (onRemaining P small u) (onRemaining P big u) :=
    join_comp (fun d => omitPeg P (u d)) small.get big.get
  rw [board, board, moves_disjoint_append _ _ (fun d hd he => by have := cross d hd d he; omega)] at reach
  exact reach

/-- A parking peg may support stationary large disks. Only the endpoints of
actual moves by large disks have to avoid the parked small tower. -/
def ParkingFree (P : Fin (sides+2)) (park : Fin (sides+1)) (big : List (Fin n))
    (c : Board n (sides+2)) (m : Move n (sides+2)) : Prop :=
  m.1 ∈ big → park ≠ omitPeg P (c m.1) ∧ park ≠ omitPeg P m.2

theorem replay_parked (P : Fin (sides+2)) (park : Fin (sides+1)) (big : List (Fin n))
    (hb : big.Pairwise (· < ·)) (c : Board n (sides+2)) (ms : List (Move n (sides+2))) (legal : LegalPath c ms)
    (off : Throughout (OffPeg P big) c ms) (free : EveryStep (ParkingFree P park big) c ms) :
    Reach (joinRanks (j := j) (fun _ => park) (onRemaining P big c))
      (joinRanks (fun _ => park) (onRemaining P big (run c ms))) (movesOf big ms) := by
  let slots := joinRanks (j := j) (fun _ => none) (some ∘ big.get)
  have order i t d e (hit : i < t) (u : slots i = some d) (v : slots t = some e) : d < e := by
    simp only [slots, joinRanks, Function.comp_apply] at u v
    split at u <;> split at v <;> try contradiction
    cases u; cases v
    apply rank_order big hb
    change i.val-j < t.val-j; omega
  have includes i d (h : slots i = some d) : d ∈ big := by
    simp only [slots, joinRanks, Function.comp_apply] at h
    split at h
    · contradiction
    · cases h; exact List.get_mem ..
  have r := replay_slots P park slots order big includes c ms legal off
    (step_mono (fun _ _ hm _ t _ _ ht => hm (includes t _ ht)) _ _ free)
  have board (u : Board n (sides+2)) :
      view P park slots u = joinRanks (j := j) (fun _ => park) (onRemaining P big u) := by
    funext i
    by_cases hi : i.val < j <;> simp [view, slots, joinRanks, hi, onRemaining]
  rwa [board, board] at r

/-- Every small-disk path can be performed while an arbitrary board of larger
disks remains fixed. -/
theorem Reach.above_fixed {a b : Board j p} {l : Nat} (r : Reach a b l) (base : Board k p) :
    Reach (joinRanks a base) (joinRanks b base) l := by
  obtain ⟨ms, legal, rfl, cost⟩ := r
  suffices h : Reach (joinRanks a base) (joinRanks (run a ms) base) ms.length from h.weaken cost
  clear cost
  induction ms generalizing a with
  | nil => exact Reach.refl _
  | cons m ms ih =>
    obtain ⟨d,dst⟩ := m
    let t : Fin (j+k) := ⟨d.val, by omega⟩
    have here : joinRanks a base t = a d := by simp [t, joinRanks, d.isLt]
    have step : Legal (joinRanks a base) (t,dst) := by
      refine ⟨by simpa [here] using legal.1.1, ?_⟩
      intro i hi
      change i.val < d.val at hi
      have lo : i.val < j := Nat.lt_trans hi d.isLt
      simpa [t, joinRanks, lo, d.isLt] using legal.1.2 (⟨i.val,lo⟩ : Fin j) hi
    have update : place (joinRanks a base) t dst = joinRanks (place a d dst) base := by
      funext i
      by_cases hi : i.val < j
      · simp [joinRanks, place, hi, Fin.ext_iff, t]
      · have ne : i ≠ t := by intro e; exact hi (e ▸ d.isLt)
        simp [joinRanks, place, hi, ne]
    obtain ⟨rest, hl, he, len⟩ := ih legal.2
    rw [← update] at hl he
    exact ⟨(t,dst) :: rest, ⟨step, hl⟩, he, Nat.succ_le_succ len⟩

def EmptyPeg (c : Board j p) := ∃ q, ∀ i, c i ≠ q

/-- Interface for the transfer and preparation estimates used in
the two endpoint conversions. Costs are only for the j smallest disks. -/
structure TrackingCosts (j p F : Nat) : Prop where
  transfer : ∀ a b : Fin p, Reach (n := j) (fun _ => a) (fun _ => b) F
  gather : ∀ (c : Board j p), EmptyPeg c → ∀ a, Reach c (fun _ => a) (3*F)

abbrev FourPegCosts (j F : Nat) := TrackingCosts j 4 F

/-- Ordinary and designated labels are actual mark choices. Auxiliary labels
allow the initial and terminal pieces of the path to be represented explicitly. -/
inductive MarkKind where
  | ordinary | designated | auxiliary
  deriving DecidableEq

structure ParkingBlock (n : Nat) (sides : Nat := 3) where
  park : Fin (sides+1)
  moves : List (Move n (sides+2))
  kind : MarkKind := .ordinary

def parkingMoves : List (ParkingBlock n sides) → List (Move n (sides+2))
  | [] => []
  | b :: bs => b.moves ++ parkingMoves bs

def lastPark (s : Fin (sides+1)) : List (ParkingBlock n sides) → Fin (sides+1)
  | [] => s
  | b :: bs => lastPark b.park bs

/-- A block runs from one placement of the mark to the next. The mark
may change at consecutive moves, and a block may have no moves. -/
def LegalParking (P : Fin (sides+2)) (big : List (Fin n)) (c : Board n (sides+2)) : List (ParkingBlock n sides) → Prop
  | [] => True
  | b :: bs => LegalPath c b.moves ∧ Throughout (OffPeg P big) c b.moves ∧
    EveryStep (ParkingFree P b.park big) c b.moves ∧ LegalParking P big (run c b.moves) bs

private theorem follow_parking (j F : Nat) (costs : TrackingCosts j (sides+1) F)
    (P : Fin (sides+2)) (big : List (Fin n)) (sorted : big.Pairwise (· < ·))
    (s : Fin (sides+1)) (c : Board n (sides+2)) (blocks : List (ParkingBlock n sides)) (valid : LegalParking P big c blocks) :
    Reach (joinRanks (j := j) (fun _ => s) (onRemaining P big c))
      (joinRanks (fun _ => lastPark s blocks) (onRemaining P big (run c (parkingMoves blocks))))
      (movesOf big (parkingMoves blocks) + blocks.length*F) := by
  induction blocks generalizing s c with
  | nil => simpa [parkingMoves, movesOf, lastPark, run] using
      Reach.refl (joinRanks (j := j) (fun _ => s) (onRemaining P big c))
  | cons b bs ih =>
    obtain ⟨legal, off, free, tail⟩ := valid
    have shift := (costs.transfer s b.park).above_fixed (onRemaining P big c)
    have replay := replay_parked (j := j) P b.park big sorted c b.moves legal off free
    have rest := ih b.park _ tail
    simp only [parkingMoves, run_append, lastPark, List.length_cons]
    apply ((shift.trans replay).trans rest).weaken
    simp only [movesOf, List.countP_append, Nat.succ_mul]; omega

/-- Follow the entire schedule with a virtual tower, then move it to a
permitted final peg. The last transfer is included even for an empty list. -/
theorem parking_evacuation (j F : Nat) (costs : TrackingCosts j (sides+1) F) (P : Fin (sides+2))
    (A X safe : Fin (sides+1)) (sa : safe ≠ A) (sx : safe ≠ X)
    (big : List (Fin n)) (sorted : big.Pairwise (· < ·))
    (c : Board n (sides+2)) (blocks : List (ParkingBlock n sides)) (valid : LegalParking P big c blocks)
    (start : onRemaining P big c = fun _ => A)
    (finish : Evacuated (fun q => q ≠ A ∧ q ≠ X) (onRemaining P big (run c (parkingMoves blocks)))) :
    evacuationDistance (j+big.length) A X ≤ movesOf big (parkingMoves blocks)+(blocks.length+1)*F := by
  have follow := follow_parking j F costs P big sorted A c blocks valid
  rw [start,join_const] at follow
  have last := (costs.transfer (lastPark A blocks) safe).above_fixed (onRemaining P big (run c (parkingMoves blocks)))
  obtain ⟨ms,legal,arrive,len⟩ := follow.trans last
  have feasible : EvacuationLength (j+big.length) A X ms.length := by
    refine ⟨ms,legal,?_,rfl⟩
    rw [arrive]
    intro i
    rcases join_index (a := fun _ : Fin j => safe) (b := onRemaining P big (run c (parkingMoves blocks))) i with
      ⟨t,ht⟩ | ⟨t,ht⟩
    · rw [ht]; exact ⟨sa,sx⟩
    · rw [ht]; exact finish t
  have best := (evacuationDistance_spec feasible).2
  rw [Nat.succ_mul]; omega

def VacantOnRemaining (P : Fin (sides+2)) (Y : List (Fin n)) (c : Board n (sides+2)) :=
  ∃ a : Fin (sides+1), ∀ d ∈ Y, omitPeg P (c d) ≠ a

abbrev VacantOnFour (P : Fin 5) (Y : List (Fin n)) (c : Board n 5) := VacantOnRemaining P Y c

/-- When no listed disk subsequently arrives on P, every disk off P at the
start stays off P throughout. For Y this follows from maximality of x. -/
theorem off_peg_of_no_arrival (P : Fin (sides+2)) (Y : List (Fin n)) (c : Board n (sides+2))
    (ms : List (Move n (sides+2))) (start : OffPeg P Y c)
    (avoids : ∀ m ∈ ms, m.1 ∈ Y → m.2 ≠ P) : Throughout (OffPeg P Y) c ms := by
  induction ms generalizing c with
  | nil => exact start
  | cons m ms ih =>
    refine ⟨start, ih _ ?_ (fun m hm => avoids m (List.mem_cons_of_mem _ hm))⟩
    intro d hd
    by_cases eq : d = m.1
    · simpa [place, eq] using avoids m List.mem_cons_self (eq ▸ hd)
    · simpa [place, eq] using start d hd

/-- The concrete list corresponding to the predicate used for M in (8). -/
def outsideCandidates (x b : Fin n) (P : Fin p) (mark : Board n p) :=
  ((List.finRange b.val).map (belowIndex b)).filter (largerOutside x b P mark)

theorem outsideCandidates_spec (x b : Fin n) (P : Fin p) (mark : Board n p) (ms : List (Move n p)) :
    let Y := outsideCandidates x b P mark
    Y.Nodup ∧ Y.length = countBelow b (largerOutside x b P mark) ∧
      (∀ d, d ∈ Y ↔ largerOutside x b P mark d = true) ∧
      movesOf Y ms = ms.countP (fun m => largerOutside x b P mark m.1) := by
  let Y := outsideCandidates x b P mark
  have mem (d : Fin n) : d ∈ Y ↔ largerOutside x b P mark d = true := by
    refine ⟨fun hm => (List.mem_filter.mp hm).2, fun hd => List.mem_filter.mpr ⟨?_,hd⟩⟩
    have below := (of_decide_eq_true hd).2.1
    let i : Fin b.val := ⟨d.val,below⟩
    have memRange : i ∈ List.finRange b.val := by
      have hi : i.val < (List.finRange b.val).length := by simp
      simp
    exact List.mem_map.mpr ⟨i,memRange,rfl⟩
  have sorted : ((List.finRange b.val).map (belowIndex b)).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i t hi ht h
    simpa [belowIndex, Fin.lt_def] using h
  refine ⟨(sorted.filter _).imp (fun h => by omega), ?_, mem, ?_⟩
  · simp [outsideCandidates, countBelow, ← List.countP_eq_length_filter, List.countP_map, Function.comp_def]
  · unfold movesOf
    have eq : (fun m : Move n p => decide (m.1 ∈ Y)) = (fun m => largerOutside x b P mark m.1) := by
      funext m
      simp [mem m.1]
    exact congrArg (fun pred => ms.countP pred) eq

theorem candidates_stay_off (x b : Fin n) (P : Fin (sides+2)) (mark : Board n (sides+2)) (ms : List (Move n (sides+2)))
    (largest : ∀ m ∈ ms, m.2 = P → m.1 ≤ x) :
    Throughout (OffPeg P (outsideCandidates x b P mark)) mark ms := by
  have mem := (outsideCandidates_spec x b P mark ms).2.2.1
  apply off_peg_of_no_arrival
  · exact fun d hd => (of_decide_eq_true ((mem d).mp hd)).2.2
  · intro m hm hd hp
    have greater := (of_decide_eq_true ((mem _).mp hd)).1
    have := largest m hm hp
    omega

/-- A real large-disk move makes the destination an empty peg for all
retained smaller disks. This supplies the endpoint preparation hypothesis. -/
theorem vacant_at_large_move (P : Fin (sides+2)) (Y : List (Fin n)) (c : Board n (sides+2)) (m : Move n (sides+2))
    (legal : Legal c m) (smaller : ∀ d ∈ Y, d < m.1)
    (off : OffPeg P Y c) (dest : m.2 ≠ P) : VacantOnRemaining P Y c :=
  ⟨omitPeg P m.2, fun d hd eq => (legal.2 d (smaller d hd)).2 (omit_inj (off d hd) dest eq)⟩

private theorem empty_selection (P : Fin (sides+2)) (Y ds : List (Fin n)) (sub : ∀ d ∈ ds, d ∈ Y)
    (c : Board n (sides+2)) (vacant : VacantOnRemaining P Y c) : EmptyPeg (onRemaining P ds c) := by
  obtain ⟨q, hq⟩ := vacant
  exact ⟨q, fun i => hq _ (sub _ (List.get_mem ..))⟩

/-- Construct the evacuation on the remaining pegs. Before and after the middle
interval we follow the parked marks. Each join costs at most 3F and the
final relocation costs at most F, even when either exterior list is empty. -/
theorem tracking_inequality
    (P : Fin (sides+2)) (A X safe : Fin (sides+1)) (safeA : safe ≠ A) (safeX : safe ≠ X)
    (Y big : List (Fin n)) (unique : Y.Nodup) (sorted : big.Pairwise (· < ·))
    (cross : ∀ d ∈ Y, ∀ e ∈ big, d < e)
    (j F : Nat) (hj : j ≤ Y.length) (costs : TrackingCosts j (sides+1) F)
    (c : Board n (sides+2)) (pre post : List (ParkingBlock n sides)) (middle : List (Move n (sides+2)))
    (start : onRemaining P big c = fun _ => A)
    (mark₀ mark₁ : Board n (sides+2)) (first : mark₀ = run c (parkingMoves pre))
    (last : mark₁ = run mark₀ middle)
    (prefixValid : LegalParking P big c pre) (middleLegal : LegalPath mark₀ middle)
    (off : Throughout (OffPeg P (Y++big)) mark₀ middle)
    (suffixValid : LegalParking P big mark₁ post)
    (empty₀ : VacantOnRemaining P Y mark₀) (empty₁ : VacantOnRemaining P Y mark₁)
    (finish : Evacuated (fun q => q ≠ A ∧ q ≠ X) (onRemaining P big (run mark₁ (parkingMoves post)))) :
    Y.length * evacuationDistance (j+big.length) A X ≤
      Y.length * (movesOf big (parkingMoves pre ++ middle ++ parkingMoves post) +
        (pre.length+post.length+7)*F) + j * movesOf Y middle := by
  obtain ⟨ds, len, increasing, sub, avg⟩ := least_moved_disks Y unique middle j hj
  subst j
  let p₀ := lastPark A pre
  have smaller i hi := cross i (sub i hi)
  have keep : Throughout (OffPeg P (ds++big)) mark₀ middle := by
    apply throughout_mono _ _ _ off
    intro u h d hd
    apply h
    rcases List.mem_append.mp hd with h | h
    · exact List.mem_append_left _ (sub _ h)
    · exact List.mem_append_right _ h
  have before := follow_parking ds.length F costs P big sorted A c pre prefixValid
  rw [start, join_const, ← first] at before
  have enter := ((costs.gather _ (empty_selection P Y ds sub mark₀ empty₀) p₀).back).above_fixed
    (onRemaining P big mark₀)
  have mid := replay_middle P ds big increasing sorted smaller mark₀ middle middleLegal keep
  rw [← last] at mid
  have leave := (costs.gather _ (empty_selection P Y ds sub mark₁ empty₁) safe).above_fixed
    (onRemaining P big mark₁)
  have after := follow_parking ds.length F costs P big sorted safe mark₁ post suffixValid
  have endMove := (costs.transfer (lastPark safe post) safe).above_fixed (onRemaining P big (run mark₁ (parkingMoves post)))
  obtain ⟨ms, legal, he, count⟩ :=
    (((((before.trans enter).trans mid).trans leave).trans after).trans endMove)
  have feasible : EvacuationLength (ds.length+big.length) A X ms.length := by
    refine ⟨ms, legal, ?_, rfl⟩
    rw [he]
    intro i
    rcases join_index (a := fun _ : Fin ds.length => safe) (b := onRemaining P big (run mark₁ (parkingMoves post))) i with
      ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht]; exact ⟨safeA,safeX⟩
    · rw [ht]; exact finish t
  have dist := (evacuationDistance_spec feasible).2
  let other := movesOf big (parkingMoves pre ++ middle ++ parkingMoves post) + (pre.length+post.length+7)*F
  have bound : evacuationDistance (ds.length+big.length) A X ≤ other + movesOf ds middle := by
    dsimp only [other]
    simp only [movesOf, List.countP_append, Nat.add_mul] at count ⊢
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left Y.length bound)
    (by rw [Nat.mul_add]; exact Nat.add_le_add_left avg _)

end Hanoi

end ModHanoiTracking
