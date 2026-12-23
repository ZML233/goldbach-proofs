import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Exact finite lattice-walk and weight-table checks (Appendices B & C, anc/verify.py)
for the Erdős–Oler conjecture proof, following G. Wang, J. Yue, and X. Zeng
(arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### Axial lattice coordinates and signed-area walk mechanics -/

/-- Six unit directions of the triangular lattice in the basis `(1, ζ)`. -/
def dirVec (d : Fin 6) : ℤ × ℤ :=
  match d.val with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | _ => (1, -1)

/-- Add an integer turn modulo 6 to a direction in `Fin 6`. -/
def addDir (d : Fin 6) (turn : ℤ) : Fin 6 :=
  ⟨(((d.val : ℤ) + turn) % 6).toNat, by omega⟩

/-- Counterclockwise 60° rotation in axial coordinates `(x, y) ↦ (-y, x + y)`. -/
def rot1 (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1 + p.2)

/-- Advance walk state `(x, y, A)` by one step in direction `d`. -/
def walkStep (st : ℤ × ℤ × ℤ) (d : Fin 6) : ℤ × ℤ × ℤ :=
  let (x, y, A) := st
  let (u, v) := dirVec d
  (x + u, y + v, A + (x * v - y * u))

/-- Execute a list of unit lattice steps from `(x, y, A)`. -/
def walkFrom (st : ℤ × ℤ × ℤ) : List (Fin 6) → ℤ × ℤ × ℤ
  | [] => st
  | d :: ds => walkFrom (walkStep st d) ds

def walkState (w : List (Fin 6)) : ℤ × ℤ × ℤ := walkFrom (0, 0, 0) w

lemma rot1_dirVec (d : Fin 6) : rot1 (dirVec d) = dirVec (d + 1) := by
  fin_cases d <;> rfl

lemma rot1_det (p q : ℤ × ℤ) :
    (rot1 p).1 * (rot1 q).2 - (rot1 p).2 * (rot1 q).1 = p.1 * q.2 - p.2 * q.1 := by
  simp only [rot1]; ring

lemma walkFrom_rot1 (x y A : ℤ) (w : List (Fin 6)) :
    walkFrom ((rot1 (x, y)).1, (rot1 (x, y)).2, A) (w.map (· + 1)) =
      let r := walkFrom (x, y, A) w
      ((rot1 (r.1, r.2.1)).1, (rot1 (r.1, r.2.1)).2, r.2.2) := by
  induction w generalizing x y A with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, walkFrom, walkStep]
    have h1 : dirVec (d + 1) = rot1 (dirVec d) := (rot1_dirVec d).symm
    rw [h1]
    have hdet := rot1_det (x, y) (dirVec d)
    have hst : ((rot1 (x, y)).1 + (rot1 (dirVec d)).1,
        (rot1 (x, y)).2 + (rot1 (dirVec d)).2,
        A + ((rot1 (x, y)).1 * (rot1 (dirVec d)).2 - (rot1 (x, y)).2 * (rot1 (dirVec d)).1)) =
        ((rot1 (x + (dirVec d).1, y + (dirVec d).2)).1,
         (rot1 (x + (dirVec d).1, y + (dirVec d).2)).2,
         A + (x * (dirVec d).2 - y * (dirVec d).1)) := by
      rw [hdet]
      simp only [rot1, Prod.mk.injEq, and_true]
      exact ⟨by omega, by omega⟩
    rw [hst]
    exact ih (x + (dirVec d).1) (y + (dirVec d).2) (A + (x * (dirVec d).2 - y * (dirVec d).1))

lemma walkState_rot1 (w : List (Fin 6)) :
    walkState (w.map (· + 1)) =
      let r := walkState w
      ((rot1 (r.1, r.2.1)).1, (rot1 (r.1, r.2.1)).2, r.2.2) := by
  unfold walkState
  have h0 : ((rot1 (0, 0)).1, (rot1 (0, 0)).2, (0 : ℤ)) = (0, 0, 0) := by rfl
  simpa only [h0] using walkFrom_rot1 0 0 0 w

lemma walkState_rot1_closed (w : List (Fin 6))
    (hx : (walkState w).1 = 0) (hy : (walkState w).2.1 = 0) :
    (walkState (w.map (· + 1))).1 = 0 ∧
    (walkState (w.map (· + 1))).2.1 = 0 ∧
    (walkState (w.map (· + 1))).2.2 = (walkState w).2.2 := by
  rw [walkState_rot1]
  dsimp only
  rw [hx, hy]
  exact ⟨rfl, rfl, rfl⟩

lemma walkState_rotN_closed (k : ℕ) (w : List (Fin 6))
    (hx : (walkState w).1 = 0) (hy : (walkState w).2.1 = 0) :
    (walkState (w.map (fun d => d + Fin.ofNat 6 k))).1 = 0 ∧
    (walkState (w.map (fun d => d + Fin.ofNat 6 k))).2.1 = 0 ∧
    (walkState (w.map (fun d => d + Fin.ofNat 6 k))).2.2 = (walkState w).2.2 := by
  induction k with
  | zero =>
    have hmap : w.map (fun d => d + Fin.ofNat 6 0) = w := by simp
    rw [hmap]; exact ⟨hx, hy, rfl⟩
  | succ k ih =>
    have hstep : ∀ d : Fin 6, d + Fin.ofNat 6 (k + 1) = (d + Fin.ofNat 6 k) + 1 := by
      intro d
      apply Fin.ext
      simp only [Fin.ofNat, Fin.val_add, Fin.val_one]
      omega
    have hmap : w.map (fun d => d + Fin.ofNat 6 (k + 1)) =
        (w.map (fun d => d + Fin.ofNat 6 k)).map (· + 1) := by
      rw [List.map_map]; congr 1; funext d; exact hstep d
    rw [hmap]
    have ⟨h1, h2, h3⟩ := walkState_rot1_closed _ ih.1 ih.2.1
    exact ⟨h1, h2, h3.trans ih.2.2⟩

/-! ### Corollary 8.5 (`walk7`): Every closed 7-step lattice walk has |A| ≤ 7 -/

private lemma dirVec_hex_bound (d : Fin 6) :
    Int.natAbs (dirVec d).1 ≤ 1 ∧ Int.natAbs (dirVec d).2 ≤ 1 ∧
    Int.natAbs ((dirVec d).1 + (dirVec d).2) ≤ 1 := by
  fin_cases d <;> decide

private lemma walkFrom_hex_dist (x y A : ℤ) (w : List (Fin 6)) :
    let r := walkFrom (x, y, A) w
    Int.natAbs (r.1 - x) ≤ w.length ∧
    Int.natAbs (r.2.1 - y) ≤ w.length ∧
    Int.natAbs ((r.1 + r.2.1) - (x + y)) ≤ w.length := by
  induction w generalizing x y A with
  | nil => simp [walkFrom]
  | cons d ds ih =>
    simp only [walkFrom, walkStep, List.length_cons]
    have ⟨h1, h2, h3⟩ := dirVec_hex_bound d
    have ⟨k1, k2, k3⟩ := ih (x + (dirVec d).1) (y + (dirVec d).2)
      (A + (x * (dirVec d).2 - y * (dirVec d).1))
    refine ⟨?_, ?_, ?_⟩ <;> omega

private def checkWalk7 (rem : ℕ) (x y A : ℤ) : Bool :=
  if Int.natAbs x > rem || Int.natAbs y > rem || Int.natAbs (x + y) > rem then true
  else match rem with
  | 0 => Int.natAbs A ≤ 7
  | rem' + 1 =>
    checkWalk7 rem' (x + 1) y (A - y) &&
    checkWalk7 rem' x (y + 1) (A + x) &&
    checkWalk7 rem' (x - 1) (y + 1) (A + x + y) &&
    checkWalk7 rem' (x - 1) y (A + y) &&
    checkWalk7 rem' x (y - 1) (A - x) &&
    checkWalk7 rem' (x + 1) (y - 1) (A - x - y)

private lemma checkWalk7_sound (rem : ℕ) (x y A : ℤ) (w : List (Fin 6))
    (hlen : w.length = rem)
    (hchk : checkWalk7 rem x y A = true)
    (hx : (walkFrom (x, y, A) w).1 = 0)
    (hy : (walkFrom (x, y, A) w).2.1 = 0) :
    Int.natAbs (walkFrom (x, y, A) w).2.2 ≤ 7 := by
  induction rem generalizing x y A w with
  | zero =>
    cases w with
    | nil =>
      simp only [walkFrom] at hx hy ⊢
      subst hx; subst hy
      simp only [checkWalk7] at hchk
      exact of_decide_eq_true hchk
    | cons _ _ => simp at hlen
  | succ rem' ih =>
    cases w with
    | nil => simp at hlen
    | cons d ds =>
      have hlen' : ds.length = rem' := by simpa using hlen
      have ⟨hd1, hd2, hd3⟩ := walkFrom_hex_dist x y A (d :: ds)
      rw [hx, hlen] at hd1
      rw [hy, hlen] at hd2
      rw [hx, hy, hlen] at hd3
      have hnb : (Int.natAbs x > rem' + 1 || Int.natAbs y > rem' + 1 ||
          Int.natAbs (x + y) > rem' + 1) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      simp only [checkWalk7, hnb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      simp only [walkFrom, walkStep] at hx hy ⊢
      fin_cases d
      · have hx' : (walkFrom (x + 1, y, A - y) ds).1 = 0 := by simpa [dirVec, sub_eq_add_neg] using hx
        have hy' : (walkFrom (x + 1, y, A - y) ds).2.1 = 0 := by simpa [dirVec, sub_eq_add_neg] using hy
        simpa [dirVec, sub_eq_add_neg] using ih (x + 1) y (A - y) ds hlen' hchk.1.1.1.1.1 hx' hy'
      · have hx' : (walkFrom (x, y + 1, A + x) ds).1 = 0 := by simpa [dirVec] using hx
        have hy' : (walkFrom (x, y + 1, A + x) ds).2.1 = 0 := by simpa [dirVec] using hy
        simpa [dirVec] using ih x (y + 1) (A + x) ds hlen' hchk.1.1.1.1.2 hx' hy'
      · have hx' : (walkFrom (x - 1, y + 1, A + x + y) ds).1 = 0 := by
          simpa [dirVec, sub_eq_add_neg, add_assoc] using hx
        have hy' : (walkFrom (x - 1, y + 1, A + x + y) ds).2.1 = 0 := by
          simpa [dirVec, sub_eq_add_neg, add_assoc] using hy
        simpa [dirVec, sub_eq_add_neg, add_assoc] using
          ih (x - 1) (y + 1) (A + x + y) ds hlen' hchk.1.1.1.2 hx' hy'
      · have hx' : (walkFrom (x - 1, y, A + y) ds).1 = 0 := by
          simpa [dirVec, sub_eq_add_neg] using hx
        have hy' : (walkFrom (x - 1, y, A + y) ds).2.1 = 0 := by
          simpa [dirVec, sub_eq_add_neg] using hy
        simpa [dirVec, sub_eq_add_neg] using
          ih (x - 1) y (A + y) ds hlen' hchk.1.1.2 hx' hy'
      · have hx' : (walkFrom (x, y - 1, A - x) ds).1 = 0 := by
          simpa [dirVec, sub_eq_add_neg] using hx
        have hy' : (walkFrom (x, y - 1, A - x) ds).2.1 = 0 := by
          simpa [dirVec, sub_eq_add_neg] using hy
        simpa [dirVec, sub_eq_add_neg] using
          ih x (y - 1) (A - x) ds hlen' hchk.1.2 hx' hy'
      · have hx' : (walkFrom (x + 1, y - 1, A - x - y) ds).1 = 0 := by
          simpa [dirVec, sub_eq_add_neg, add_assoc] using hx
        have hy' : (walkFrom (x + 1, y - 1, A - x - y) ds).2.1 = 0 := by
          simpa [dirVec, sub_eq_add_neg, add_assoc] using hy
        simpa [dirVec, sub_eq_add_neg, add_assoc] using
          ih (x + 1) (y - 1) (A - x - y) ds hlen' hchk.2 hx' hy'

private lemma checkWalk7_true : checkWalk7 6 1 0 0 = true := by
  decide +kernel

/-- Corollary 8.5 (`walk7`): Any closed 7-step walk in the triangular lattice has
normalized signed area `|A| ≤ 7`. -/
theorem walk7_area_le_seven (w : List (Fin 6)) (hlen : w.length = 7)
    (hx : (walkState w).1 = 0) (hy : (walkState w).2.1 = 0) :
    Int.natAbs (walkState w).2.2 ≤ 7 := by
  cases w with
  | nil => simp at hlen
  | cons d0 ds =>
    have hlen' : ds.length = 6 := by simpa using hlen
    let k : ℕ := (6 - d0.val) % 6
    have ⟨hx', hy', hA'⟩ := walkState_rotN_closed k (d0 :: ds) hx hy
    rw [← hA']
    have hd0 : d0 + Fin.ofNat 6 k = 0 := by
      simp only [k]; fin_cases d0 <;> decide
    have hmap : (d0 :: ds).map (fun d => d + Fin.ofNat 6 k) =
        (0 : Fin 6) :: ds.map (fun d => d + Fin.ofNat 6 k) := by
      rw [List.map_cons, hd0]
    rw [hmap] at hx' hy' ⊢
    have hstep0 : walkState ((0 : Fin 6) :: ds.map (fun d => d + Fin.ofNat 6 k)) =
        walkFrom (1, 0, 0) (ds.map (fun d => d + Fin.ofNat 6 k)) := rfl
    rw [hstep0] at hx' hy' ⊢
    exact checkWalk7_sound 6 1 0 0 (ds.map (fun d => d + Fin.ofNat 6 k)) (by simp [hlen'])
      checkWalk7_true hx' hy'

/-! ### Exact open-arc signed area checks (Section 8) -/

lemma arc_6_area : walkState [0, 1, 2, 3, 4, 4] = (-1, 0, 7) := by decide
lemma arc_5_rep0_area : walkState [0, 0, 1, 2, 3] = (0, 2, 7) := by decide
lemma arc_5_rep1_area : walkState [0, 1, 1, 2, 3] = (-1, 3, 8) := by decide

/-! ### 11-step closed rim patterns (Lemma 8.2, adjacent 8-7 with regular opposites) -/

def rim11Walk (h : Fin 11 → ℕ) : List (Fin 6) :=
  let rec go (j : ℕ) (d : Fin 6) : ℕ → List (Fin 6)
    | 0 => []
    | rem + 1 =>
      let i : Fin 11 := ⟨(j + 1) % 11, Nat.mod_lt _ (by decide)⟩
      let turn : ℤ := (if i.val ≠ 0 ∧ i.val ≠ 6 then 1 else 0) - (h i : ℤ)
      d :: go (j + 1) (addDir d turn) rem
  go 0 0 11

def hFromTriple11 (a b c : Fin 11) (i : Fin 11) : ℕ :=
  (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = c then 1 else 0)

theorem rim11_no_area_15 (a b c : Fin 11)
    (ha : a.val ≠ 0 ∧ a.val ≠ 6) (hb : b.val ≠ 0 ∧ b.val ≠ 6) (hc : c.val ≠ 0 ∧ c.val ≠ 6)
    (hmax : ¬ (a = b ∧ b = c)) :
    let r := walkState (rim11Walk (hFromTriple11 a b c))
    ¬ (r.1 = 0 ∧ r.2.1 = 0 ∧ r.2.2 = 15) := by
  revert a b c
  decide +kernel

/-! ### 12-step closed rim patterns (Lemma 8.3, three adjacent degree-7 vertices) -/

def rim12Walk (h : Fin 12 → ℕ) : List (Fin 6) :=
  let rec go (j : ℕ) (d : Fin 6) : ℕ → List (Fin 6)
    | 0 => []
    | rem + 1 =>
      let i : Fin 12 := ⟨(j + 1) % 12, Nat.mod_lt _ (by decide)⟩
      let turn : ℤ := (if i.val % 4 ≠ 0 then 1 else 0) - (h i : ℤ)
      d :: go (j + 1) (addDir d turn) rem
  go 0 0 12

def hFromTriple12 (a b c : Fin 12) (i : Fin 12) : ℕ :=
  (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = c then 1 else 0)

theorem rim12_closed_classify (a b c : Fin 12)
    (hmax : ¬ (a = b ∧ b = c))
    (hwt : let h := hFromTriple12 a b c
           let m := h 0 + h 4 + h 8
           let mid := h 2 + h 6 + h 10
           (3 : ℤ) - 2 * m + mid < 2)
    (hx : (walkState (rim12Walk (hFromTriple12 a b c))).1 = 0)
    (hy : (walkState (rim12Walk (hFromTriple12 a b c))).2.1 = 0) :
    let h := hFromTriple12 a b c
    (h 0 = 1 ∧ h 4 = 1 ∧ h 8 = 1) ∨
    (h 0 = 2 ∧ h 6 = 1) ∨ (h 4 = 2 ∧ h 10 = 1) ∨ (h 8 = 2 ∧ h 2 = 1) := by
  revert a b c
  decide +kernel

/-! ### 13-step closed rim patterns (Lemma 8.2, distance 2, two negatives on 8-link) -/

def rim13Walk (i0 : Fin 8) : List (Fin 6) :=
  let rec go (idx : ℕ) (d : Fin 6) : ℕ → List (Fin 6)
    | 0 => []
    | rem + 1 =>
      let junc := idx = 0 || idx = 7
      let neg := idx = i0.val || idx = (i0.val + 3) % 8 || idx = 12
      let turn : ℤ := (if junc then -1 else 1) - (if neg then 1 else 0)
      let d' := addDir d turn
      d' :: go (idx + 1) d' rem
  go 0 0 13

theorem rim13_closed_classify (i0 : Fin 8)
    (hx : (walkState (rim13Walk i0)).1 = 0)
    (hy : (walkState (rim13Walk i0)).2.1 = 0) :
    (i0.val = 5 ∧ (walkState (rim13Walk i0)).2.2 = 15) ∨
    (i0.val = 4 ∧ (walkState (rim13Walk i0)).2.2 = 17) := by
  revert i0
  decide +kernel

/-! ### 15-step closed rim patterns (Lemma 8.6, three independent 7s with common neighbor O) -/

def rim15Walk (a b c : Fin 15) : List (Fin 6) :=
  let rec go (idx : ℕ) (d : Fin 6) : ℕ → List (Fin 6)
    | 0 => []
    | rem + 1 =>
      let junc := idx = 0 || idx = 5 || idx = 10
      let neg := idx = a.val || idx = b.val || idx = c.val
      let turn : ℤ := (if junc then -1 else 1) - (if neg then 1 else 0)
      let d' := addDir d turn
      d' :: go (idx + 1) d' rem
  go 0 0 15

theorem rim15_closed_area23 (a b c : Fin 15)
    (hab : a < b) (hbc : b < c)
    (hx : (walkState (rim15Walk a b c)).1 = 0)
    (hy : (walkState (rim15Walk a b c)).2.1 = 0)
    (hA : (walkState (rim15Walk a b c)).2.2 = 23) :
    (a.val = 0 ∧ b.val = 1 ∧ c.val = 8) ∨
    (a.val = 0 ∧ b.val = 7 ∧ c.val = 14) ∨
    (a.val = 2 ∧ b.val = 9 ∧ c.val = 10) ∨
    (a.val = 3 ∧ b.val = 10 ∧ c.val = 11) ∨
    (a.val = 4 ∧ b.val = 5 ∧ c.val = 12) ∨
    (a.val = 5 ∧ b.val = 6 ∧ c.val = 13) := by
  revert a b c
  decide +kernel

end Conjectures.ArxivProblems.TriangularMinusOneAux
