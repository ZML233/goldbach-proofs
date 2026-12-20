import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Affine
import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Queue

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP.Affine

/-- One active label and enough padding for the clock to advance by ten times the width.
The low digit carries the symbol and the other digits record the translation. -/
def token (r a w : ℕ) := (10*r+a) :: List.replicate (10*w-1) (10*r)

def dataWord (r x : ℕ) := copies x (token r 1 1) ++ token r 2 1
def stateWord (A : Affine) (r k j : ℕ) :=
  copies k (token r 3 A.m) ++ token r 4 (2*A.m-j-1)

variable (A : Affine)

def prev (i : ℕ) := if i = 0 then A.m-1 else i-1

def action (i a : ℕ) :=
  if a = 5 then (if i+1 = A.m then token 0 3 A.m else [])
  else if a = 6 then token 0 4 (2*A.m-i-1)
  else if a = 7 then copies (A.row (A.prev i)).1 (token 0 1 1)
  else if a = 8 then dataWord 0 (A.row (A.prev i)).2
  else []

def loom : Loom where
  p := 10*A.m
  pos := by have := A.pos; omega
  target := 6
  table v := if v % 10 = 0 then [] else if v % 10 < 5 then token 0 (v % 10 + 4) A.m
    else A.action (v / 10) (v % 10)

theorem token_shift {r a : ℕ} (hr : r < A.m) (ha : a < 10) (w : ℕ) :
    shift A.loom.p (10*r) (token 0 a w) = token r a w := by
  simp [shift, token, loom, Nat.mod_eq_of_lt (show 10*r+a < 10*A.m by omega),
    Nat.mod_eq_of_lt (show 10*r < 10*A.m by omega)]

theorem copies_shift {r : ℕ} (hr : r < A.m) (n : ℕ) :
    shift A.loom.p (10*r) (copies n (token 0 1 1)) = copies n (token r 1 1) := by
  unfold shift
  rw [copies.map]
  exact congrArg (copies n) (A.token_shift hr (by decide : 1 < 10) 1)

theorem data_shift {r : ℕ} (hr : r < A.m) (n : ℕ) :
    shift A.loom.p (10*r) (dataWord 0 n) = dataWord r n := by
  unfold dataWord shift
  rw [List.map_append]
  exact congrArg₂ List.append (A.copies_shift hr n) (A.token_shift hr (by decide : 2 < 10) 1)

theorem token_scan {i r a w : ℕ} (_hi : i < A.m) (hw : 0 < w)
    (hn : 10*r+a ≠ 6) :
    A.loom.Scan (10*i) (token r a w) (10*((i+w) % A.m))
      (A.loom.output (10*i) (10*r+a)) := by
  have h : 10*r ≠ A.loom.target := by change 10*r ≠ 6; omega
  have ht : A.loom.table (10*r) = [] := by simp [loom]
  have hs := Loom.Scan.cons (i:=10*i) (v:=10*r+a) (L:=A.loom) hn
    (Loom.Scan.idle h ht (Nat.mod_lt _ A.loom.pos) (10*w-1))
  rw [List.append_nil, Nat.mod_add_mod, show 10*i+1+(10*w-1) = 10*(i+w) by omega,
    show A.loom.p = 10*A.m from rfl, Nat.mul_mod_mul_left] at hs
  exact hs

theorem data_scan {i r a w : ℕ} (hi : i < A.m) (hw : 0 < w)
    (ha : 1 ≤ a) (hb : a < 5) :
    A.loom.Scan (10*i) (token r a w) (10*((i+w) % A.m)) (token i (a+4) A.m) := by
  have h := A.token_scan (r:=r) (a:=a) hi hw (by omega)
  have he : A.loom.table (10*r+a) = token 0 (a+4) A.m := by
    simp only [loom, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : a < 10), hb,
      ite_eq_right (by omega : a ≠ 0), ite_true]
  unfold Loom.output at h
  rw [he, A.token_shift hi (by omega)] at h
  exact h

theorem dispatch_scan {u i a : ℕ} (hu : u < A.m) (ha : 5 ≤ a) (hb : a ≤ 8)
    (hn : 10*i+a ≠ 6) :
    A.loom.Scan (10*u) (token i a A.m) (10*u)
      (shift A.loom.p (10*u) (A.action i a)) := by
  have h := A.token_scan hu A.pos hn
  have he : A.loom.table (10*i+a) = A.action i a := by
    have hd : (10*i+a)/10 = i := by omega
    simp only [loom, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : a < 10), hd,
      ite_eq_right (by omega : a ≠ 0), ite_eq_right (by omega : ¬a < 5)]
  unfold Loom.output at h
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hu] at h
  exact h

/-- Execute two passes together. All second-pass packets have a clock period as length. -/
def Dual (u i j : ℕ) (l y : List ℕ) :=
  ∃ z, A.loom.Scan (10*i) l (10*j) z ∧ A.loom.Scan (10*u) z (10*u) y

variable {A} {u i j k r : ℕ} {l y l' y' : List ℕ}

theorem Dual.append (h : A.Dual u i j l y) (g : A.Dual u j k l' y') :
    A.Dual u i k (l++l') (y++y') := by
  obtain ⟨_, h, h'⟩ := h
  obtain ⟨_, g, g'⟩ := g
  exact ⟨_, h.append g, h'.append g'⟩

theorem Dual.repeat (h : A.Dual u i i l y) (n : ℕ) :
    A.Dual u i i (copies n l) (copies n y) := by
  obtain ⟨_, h, h'⟩ := h
  exact ⟨_, h.repeat n, h'.repeat n⟩

theorem Dual.back (h : A.Dual u i u l y) (g : A.loom.Reaches (10*u) y) :
    A.loom.Reaches (10*i) l := by
  obtain ⟨_, h, h'⟩ := h
  exact h.before (h'.before g)

theorem Dual.fwd {n : ℕ} (h : A.Dual u i u l y) (hl : 0 < l.length)
    (g : A.loom.Hit (10*i) l n) :
    ∃ m < n, A.loom.Hit (10*u) y m := by
  obtain ⟨_, h, h'⟩ := h
  obtain ⟨_, he, hg⟩ := h.full g
  obtain ⟨m, he', hg'⟩ := h'.full hg
  exact ⟨m, by omega, hg'⟩

end ThreePCP.Affine
