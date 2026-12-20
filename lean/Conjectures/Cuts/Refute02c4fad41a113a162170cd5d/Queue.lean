import Mathlib.Data.List.Basic
import Mathlib.Data.List.Flatten
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

def copies {α : Type} (n : ℕ) (w : List α) := (List.replicate n w).flatten

namespace copies
variable {α β : Type} (n m : ℕ) (w : List α)
@[simp] theorem zero : copies 0 w = [] := rfl
theorem succ : copies (n+1) w = w ++ copies n w := by simp [copies, List.replicate_succ]
theorem add : copies (n+m) w = copies n w ++ copies m w := by
  simp only [copies, List.replicate_add, List.flatten_append]
theorem last : copies (n+1) w = copies n w ++ w := by rw [add, succ, zero, List.append_nil]
@[simp] theorem length : (copies n w).length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => simp only [succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
theorem map (f : α → β) : (copies n w).map f = copies n (w.map f) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ, List.map_append, ih, succ]
end copies

structure Loom where
  p : ℕ
  pos : 0 < p
  target : ℕ
  table : ℕ → List ℕ

def shift (p i : ℕ) (w : List ℕ) := w.map fun x => (i+x) % p

namespace Loom

def output (L : Loom) (i v : ℕ) := shift L.p i (L.table v)

inductive Hit (L : Loom) : ℕ → List ℕ → ℕ → Prop
  | now {i tail} : L.Hit i (L.target :: tail) 0
  | next {i v tail n} : v ≠ L.target →
      L.Hit ((i+1) % L.p) (tail ++ L.output i v) n → L.Hit i (v :: tail) (n+1)

def Reaches (L : Loom) (i : ℕ) (w : List ℕ) := ∃ n, L.Hit i w n

/-- A safe pass through the initial part of the input. Appended labels wait at the back. -/
inductive Scan (L : Loom) : ℕ → List ℕ → ℕ → List ℕ → Prop
  | nil (i) : L.Scan i [] i []
  | cons {v i xs j ys} : v ≠ L.target → L.Scan ((i+1) % L.p) xs j ys →
      L.Scan i (v :: xs) j (L.output i v ++ ys)

variable {L : Loom} {i j k v n : ℕ} {l r y z : List ℕ}

theorem Scan.one (h : v ≠ L.target) : L.Scan i [v] ((i+1) % L.p) (L.output i v) := by
  simpa using Scan.cons (i:=i) h (Scan.nil _)

theorem Scan.append (h : L.Scan i l j y) (g : L.Scan j r k z) :
    L.Scan i (l++r) k (y++z) := by
  induction h with
  | nil => simpa
  | cons hv _ ih => rw [List.cons_append, List.append_assoc]; exact .cons hv (ih g)

theorem Scan.repeat (h : L.Scan i l i y) (m : ℕ) :
    L.Scan i (copies m l) i (copies m y) := by
  induction m with
  | zero => exact .nil _
  | succ m ih => rw [copies.succ, copies.succ]; exact h.append ih

theorem Scan.fwd (h : L.Scan i l j y) (r : List ℕ) (hh : L.Hit i (l++r) n) :
    ∃ m, n = m + l.length ∧ L.Hit j (r++y) m := by
  induction h generalizing r n with
  | nil => exact ⟨n, rfl, by simpa using hh⟩
  | @cons v i xs j ys hv _ ih =>
    rw [List.cons_append] at hh
    cases hh with
    | now => exact False.elim (hv rfl)
    | @next _ _ _ a _ ha =>
      rw [List.append_assoc] at ha
      obtain ⟨m, he, hm⟩ := ih _ ha
      rw [List.append_assoc] at hm
      exact ⟨m, by simp [he, Nat.add_assoc], hm⟩

theorem Scan.back (h : L.Scan i l j y) (r : List ℕ) (hh : L.Reaches j (r++y)) :
    L.Reaches i (l++r) := by
  induction h generalizing r with
  | nil => simpa using hh
  | @cons v i xs j ys hv _ ih =>
    rw [← List.append_assoc] at hh
    obtain ⟨m, hm⟩ := ih _ hh
    rw [← List.append_assoc] at hm
    exact ⟨m+1, .next hv hm⟩

theorem Scan.full (h : L.Scan i l j y) (hh : L.Hit i l n) :
    ∃ m, n = m + l.length ∧ L.Hit j y m := by
  simpa using h.fwd [] (by simpa using hh : L.Hit i (l++[]) n)

theorem Scan.before (h : L.Scan i l j y) (hh : L.Reaches j y) : L.Reaches i l := by
  simpa using h.back [] hh

theorem Scan.idle (h : v ≠ L.target) (ht : L.table v = []) (hi : i < L.p) (a : ℕ) :
    L.Scan i (List.replicate a v) ((i+a) % L.p) [] := by
  induction a generalizing i with
  | zero => simpa [Nat.mod_eq_of_lt hi] using Scan.nil (L:=L) i
  | succ a ih =>
    have g := Scan.cons (i:=i) h (ih (i:=(i+1) % L.p) (Nat.mod_lt _ L.pos))
    simpa [output, shift, ht, List.replicate_succ, Nat.mod_add_mod, Nat.add_assoc,
      Nat.add_comm 1] using g

end Loom
end ThreePCP
