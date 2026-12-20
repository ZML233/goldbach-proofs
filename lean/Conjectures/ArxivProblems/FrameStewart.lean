import Conjectures.ArxivProblems.FrameStewart.Exact
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Bounds.Defs

/-
SPDX-License-Identifier: Apache-2.0

L-arxiv-problems-frame-stewart: Frame-Stewart optimality for the multi-peg
Tower of Hanoi.

Ported and consolidated from agolkjaoi/frame-stewart-lean
(PALOMAR-2026-12-19-000099, commit 941154e5, MIT License; Copyright (c) 2026
agolkjaoi) and Formal Conjectures (Apache-2.0 License; Copyright 2026 The
Formal Conjectures Authors).

Upstream MIT notice:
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

namespace FrameStewartBridge

open Hanoi (Board Move Legal LegalPath place run)

private def LegalMove {n p : ℕ} (x y : Fin n → Fin p) : Prop :=
  ∃ d : Fin n, x d ≠ y d ∧ (∀ i, i ≠ d → x i = y i) ∧
    ∀ i, i < d → x i ≠ x d ∧ x i ≠ y d

private def transferLengths {p : ℕ} (n : ℕ) (s t : Fin p) : Set ℕ :=
  {m | ∃ path : Fin (m + 1) → Fin n → Fin p,
    path 0 = (fun _ ↦ s) ∧ path (Fin.last m) = (fun _ ↦ t) ∧
    ∀ i : Fin m, LegalMove (path i.castSucc) (path i.succ)}

private def frameStewartRec : ℕ → ℕ → ℕ
  | _, 0 => 0
  | _, 1 => 1
  | p, k + 2 =>
    if p ≤ 3 then 2 ^ (k + 2) - 1
    else (Finset.univ : Finset (Fin (k + 1))).inf' Finset.univ_nonempty fun i ↦
      2 * frameStewartRec p (i.val + 1) + frameStewartRec (p - 1) (k + 1 - i.val)
termination_by _ n => n
decreasing_by all_goals omega

private theorem frameStewartRec_zero (p : ℕ) : frameStewartRec p 0 = 0 := by
  rw [frameStewartRec]

private theorem frameStewartRec_one (p : ℕ) : frameStewartRec p 1 = 1 := by
  rw [frameStewartRec]

private theorem move_iff {n p : ℕ} (x y : Board n p) :
    LegalMove x y ↔ ∃ d a, Legal x (d, a) ∧ place x d a = y := by
  constructor
  · rintro ⟨d, hd, fix, clear⟩
    refine ⟨d, y d, ⟨hd, clear⟩, ?_⟩
    funext i
    by_cases h : i = d
    · subst i
      simp [place]
    · simpa [place, h] using fix i h
  · rintro ⟨d, a, legal, rfl⟩
    refine ⟨d, ?_, ?_, ?_⟩
    · simpa [place] using legal.1
    · intro i hi
      simp [place, hi]
    · intro i hi
      simpa [place] using legal.2 i hi

private theorem path_iff {n p : ℕ} (m : ℕ) (x y : Board n p) :
    (∃ path : Fin (m + 1) → Board n p,
      path 0 = x ∧ path (Fin.last m) = y ∧
      ∀ i : Fin m, LegalMove (path i.castSucc) (path i.succ)) ↔
    ∃ ms : List (Move n p), LegalPath x ms ∧ run x ms = y ∧ ms.length = m := by
  induction m generalizing x with
  | zero =>
    constructor
    · rintro ⟨path, hs, ht, _⟩
      exact ⟨[], trivial, hs.symm.trans ht, rfl⟩
    · rintro ⟨ms, _, ht, hm⟩
      obtain rfl := List.eq_nil_of_length_eq_zero hm
      exact ⟨fun _ ↦ x, rfl, ht, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    constructor
    · rintro ⟨path, rfl, ht, steps⟩
      have first : LegalMove (path 0) (path (Fin.succ 0)) := steps 0
      obtain ⟨d, a, hd, he⟩ := (move_iff _ _).mp first
      obtain ⟨ms, hl, hr, hm⟩ := (ih (path (Fin.succ 0))).mp
        ⟨fun i ↦ path i.succ, rfl, ht, fun i ↦ steps i.succ⟩
      rw [← he] at hl hr
      exact ⟨(d, a) :: ms, ⟨hd, hl⟩, hr, congrArg Nat.succ hm⟩
    · rintro ⟨ms, hl, hr, hm⟩
      cases ms with
      | nil => cases hm
      | cons move ms =>
        obtain ⟨d, a⟩ := move
        obtain ⟨hd, hl⟩ := hl
        obtain ⟨path, hs, ht, steps⟩ := (ih (place x d a)).mpr
          ⟨ms, hl, hr, Nat.succ.inj hm⟩
        let full : Fin (m + 2) → Board n p := Fin.cons x path
        have tail (i : Fin (m + 1)) : full i.succ = path i := Fin.cons_succ ..
        have start : full 0 = x := Fin.cons_zero ..
        refine ⟨full, start, (tail _).trans ht, ?_⟩
        intro i
        cases i using Fin.cases with
        | zero =>
          change LegalMove (full 0) (full (Fin.succ 0))
          rw [start, tail, hs]
          exact (move_iff _ _).mpr ⟨d, a, hd, rfl⟩
        | succ j =>
          change LegalMove (full j.castSucc.succ) (full j.succ.succ)
          rw [tail, tail]
          exact steps j

private theorem lengths_iff {n p : ℕ} (m : ℕ) (s t : Fin p) :
    m ∈ transferLengths n s t ↔
    ∃ ms : List (Move n p), LegalPath (fun _ ↦ s) ms ∧
      run (fun _ ↦ s) ms = (fun _ ↦ t) ∧ ms.length = m :=
  path_iff m _ _

private theorem three (n : ℕ) : frameStewartRec 3 n = 2 ^ n - 1 := by
  match n with
  | 0 => rw [frameStewartRec_zero]; rfl
  | 1 => rw [frameStewartRec_one]; rfl
  | k + 2 => rw [frameStewartRec, ite_eq_left (by decide)]

private theorem split_eq (i k : ℕ) :
    frameStewartRec (i + 4) (k + 2) =
    (Finset.univ : Finset (Fin (k + 1))).inf' Finset.univ_nonempty fun j ↦
      2 * frameStewartRec (i + 4) (j.val + 1) + frameStewartRec (i + 3) (k + 1 - j.val) := by
  rw [frameStewartRec, ite_eq_right (by omega)]
  rfl

private theorem split_le (i u k : ℕ) (hu : 0 < u) (hk : 0 < k) :
    frameStewartRec (i + 4) (u + k) ≤
      2 * frameStewartRec (i + 4) u + frameStewartRec (i + 3) k := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [show a.succ + b.succ = a + b + 2 by omega, split_eq]
  let j : Fin (a + b + 1) := ⟨a, by omega⟩
  have sub : a + b + 1 - j.val = b.succ := by dsimp [j]; omega
  exact Finset.inf'_le_of_le _ (Finset.mem_univ j) (by rw [sub])

private theorem split_attained (i n : ℕ) (hn : 2 ≤ n) :
    ∃ u k, 0 < u ∧ 0 < k ∧ n = u + k ∧
      frameStewartRec (i + 4) n =
        2 * frameStewartRec (i + 4) u + frameStewartRec (i + 3) k := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  rw [split_eq]
  obtain ⟨j, _, h⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty (α := Fin (r + 1)))
    (fun j ↦ 2 * frameStewartRec (i + 4) (j.val + 1) + frameStewartRec (i + 3) (r + 1 - j.val))
  exact ⟨j.val + 1, r + 1 - j.val, by omega, by omega, by omega, h⟩

private theorem extra_peg (p n : ℕ) (hp : 3 ≤ p) :
    frameStewartRec (p + 1) n ≤ frameStewartRec p n := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · by_cases h : p = 3
      · subst p
        obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
        have hsplit := split_le 0 1 (r + 1) (by decide) (by omega)
        rw [show 1 + (r + 1) = r + 2 by omega, frameStewartRec_one, three] at hsplit
        rw [three, Nat.pow_succ 2 (r + 1)]
        have pow := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ r + 1 by omega)
        rw [Nat.pow_one] at pow
        exact hsplit.trans (by omega)
      · obtain ⟨i, rfl⟩ : ∃ i, p = i + 4 := ⟨p - 4, by omega⟩
        obtain ⟨u, k, hu, hk, rfl, eq⟩ := split_attained i n hn
        have small := ih u (by omega) (i + 4) (by omega)
        have big := ih k (by omega) (i + 3) (by omega)
        rw [eq]
        exact (split_le (i + 1) u k hu hk).trans
          (Nat.add_le_add (Nat.mul_le_mul_left 2 small) big)
    · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
      · rw [frameStewartRec_zero, frameStewartRec_zero]
      · rw [frameStewartRec_one, frameStewartRec_one]

private theorem recurrence : Hanoi.FrameStewartRecurrence frameStewartRec := by
  refine ⟨three, fun i ↦ frameStewartRec_zero _, ?_, ?_⟩
  · intro i u k hk
    by_cases hu : u = 0
    · subst u
      rw [Nat.zero_add, frameStewartRec_zero, Nat.mul_zero, Nat.zero_add]
      exact extra_peg (i + 3) k (by omega)
    · exact split_le i u k (by omega) hk
  · intro i n hn
    by_cases he : n = 1
    · subst n
      refine ⟨0, 1, Nat.zero_lt_one, rfl, ?_⟩
      rw [frameStewartRec_zero, frameStewartRec_one, frameStewartRec_one]
    · obtain ⟨u, k, _, hk, eq, hs⟩ := split_attained i n (by omega)
      exact ⟨u, k, hk, eq, hs⟩

private theorem value_eq (p n : ℕ) (hp : 3 ≤ p) :
    frameStewartRec p n = Hanoi.frameStewart p n :=
  Hanoi.FrameStewartRecurrence.unique recurrence Hanoi.frameStewart_recurrence p n hp

private theorem least (p n : ℕ) (hp : 3 ≤ p) (s t : Fin p) (hst : s ≠ t) :
    IsLeast (transferLengths n s t) (frameStewartRec p n) := by
  rw [value_eq p n hp]
  obtain ⟨attain, lower⟩ := Hanoi.frame_stewart_exact p n hp s t hst
  refine ⟨(lengths_iff _ _ _).mpr attain, ?_⟩
  intro m hm
  obtain ⟨ms, hl, ht, rfl⟩ := (lengths_iff _ _ _).mp hm
  exact lower ms hl ht

private theorem eq_of_sInf_rec (T : ℕ → ℕ → ℕ)
    (h0 : ∀ p, T p 0 = 0)
    (h1 : ∀ p, T p 1 = 1)
    (hrec : ∀ p n : ℕ, 2 ≤ n → T p n = if p ≤ 3 then 2 ^ n - 1 else
      sInf {l : ℕ | ∃ i : ℕ, 0 < i ∧ i < n ∧ l = 2 * T p i + T (p - 1) (n - i)}) :
    ∀ n p : ℕ, 3 ≤ p → T p n = frameStewartRec p n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hp
    match n with
    | 0 => rw [h0, frameStewartRec_zero]
    | 1 => rw [h1, frameStewartRec_one]
    | k + 2 =>
      rw [hrec p (k + 2) (by omega), frameStewartRec]
      by_cases hp3 : p ≤ 3
      · rw [ite_eq_left hp3, ite_eq_left hp3]
      · rw [ite_eq_right hp3, ite_eq_right hp3]
        set S : Set ℕ :=
          {l : ℕ | ∃ i : ℕ, 0 < i ∧ i < k + 2 ∧ l = 2 * T p i + T (p - 1) (k + 2 - i)}
        set f : Fin (k + 1) → ℕ :=
          fun j ↦ 2 * frameStewartRec p (j.val + 1) + frameStewartRec (p - 1) (k + 1 - j.val)
        have hmem_iff : ∀ l, l ∈ S ↔ ∃ j : Fin (k + 1), l = f j := by
          intro l
          constructor
          · rintro ⟨i, hi0, hik, rfl⟩
            refine ⟨⟨i - 1, by omega⟩, ?_⟩
            dsimp [f]
            have h1' : i - 1 + 1 = i := by omega
            have h2' : k + 1 - (i - 1) = k + 2 - i := by omega
            rw [h1', h2', ih i hik p hp, ih (k + 2 - i) (by omega) (p - 1) (by omega)]
          · rintro ⟨j, rfl⟩
            refine ⟨j.val + 1, by omega, by omega, ?_⟩
            dsimp [f]
            have h2' : k + 2 - (j.val + 1) = k + 1 - j.val := by omega
            rw [h2', ih (j.val + 1) (by omega) p hp, ih (k + 1 - j.val) (by omega) (p - 1) (by omega)]
        have hSne : S.Nonempty := ⟨f ⟨0, by omega⟩, (hmem_iff _).mpr ⟨⟨0, by omega⟩, rfl⟩⟩
        apply le_antisymm
        · exact Finset.le_inf' Finset.univ_nonempty f fun j _ ↦
            Nat.sInf_le ((hmem_iff (f j)).mpr ⟨j, rfl⟩)
        · obtain ⟨j, hj⟩ := (hmem_iff (sInf S)).mp (Nat.sInf_mem hSne)
          rw [hj]
          exact Finset.inf'_le f (Finset.mem_univ j)

end FrameStewartBridge

theorem Conjectures.ArxivProblems.FrameStewart : (by
  classical
  exact
    ∀ T : ℕ → ℕ → ℕ, (∀ p, T p 0 = 0) → (∀ p, T p 1 = 1) → (∀ p n : ℕ, 2 ≤ n → T p n = if p ≤ 3 then 2^n-1 else sInf {l : ℕ | ∃ i : ℕ, 0 < i ∧ i < n ∧ l = 2*T p i + T (p-1) (n-i)}) →
    ∀ p n : ℕ, 3 ≤ p → 1 ≤ n → ∀ s t : Fin p, s ≠ t → IsLeast {m : ℕ | ∃ w : Fin (m+1) → Fin n → Fin p, w 0=(fun _ => s) ∧ w (Fin.last m)=(fun _ => t) ∧ ∀ i : Fin m, let x := w i.castSucc
    let y := w i.succ
    ∃ d, x d ≠ y d ∧ (∀ j, j ≠ d → x j=y j) ∧ ∀ j, j < d → x j ≠ x d ∧ x j ≠ y d} (T p n)) := by
  intro T h0 h1 hrec p n hp _ s t hst
  rw [FrameStewartBridge.eq_of_sInf_rec T h0 h1 hrec n p hp]
  exact FrameStewartBridge.least p n hp s t hst
