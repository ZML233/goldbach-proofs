import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SierksmaThirteen

inductive BitTrie (α : Type) where
  | leaf : α → BitTrie α
  | node : BitTrie α → BitTrie α → BitTrie α

def BitTrie.get {α : Type} (default : α) : BitTrie α → List Bool → α
  | .leaf a, _ => a
  | .node l _, false :: bs => l.get default bs
  | .node _ r, true :: bs => r.get default bs
  | _, [] => default

def flip (w : List Bool) : List Bool := w.map Bool.not

def fluxOf (t : BitTrie Int) : List Bool → Int
  | [] => 0
  | false :: bs => t.get 0 bs
  | true :: bs => -(t.get 0 (flip bs))

theorem fluxOf_flip (t : BitTrie Int) (w : List Bool) :
    fluxOf t (flip w) = -fluxOf t w := by
  cases w with
  | nil => rfl
  | cons b bs =>
    cases b <;> simp [fluxOf, flip, Function.comp_def]

def splits {α : Type} (w : List α) : List (List α × α × List α) :=
  w.zipIdx.map fun p => (w.take p.2, p.1, w.drop (p.2 + 1))

def startSum (t : BitTrie Int) (w : List Bool) : Int :=
  ((splits w).map fun (u, b, v) =>
    if b then fluxOf t (v ++ flip u) else fluxOf t (flip v ++ u)).sum

def jump (t : BitTrie Int) (u v : List Bool) : Int :=
  fluxOf t (u ++ false :: true :: v) - fluxOf t (u ++ true :: false :: v)

def pairScore (t : BitTrie Int) (u v : List Bool) : Int :=
  jump t u v + jump t v (flip u)

def ways : Nat → List Bool → Nat
  | 0, w => if w.isEmpty then 1 else 0
  | _ + 1, [] => 0
  | k + 1, a :: w =>
    ((splits w).map fun (u, b, v) =>
      if a == b then 0 else
        ((splits v).map fun (p, c, q) =>
          if a == c then ways k (u ++ p ++ q) else 0).sum).sum

def waysStep (prev : BitTrie Nat) : List Bool → Nat
  | [] => 0
  | a :: w =>
    ((splits w).map fun (u, b, v) =>
      if a == b then 0 else
        ((splits v).map fun (p, c, q) =>
          if a == c then prev.get 0 (u ++ p ++ q) else 0).sum).sum

def checkWords (p : List Bool → Bool) : Nat → List Bool → Bool
  | 0, w => p w
  | n + 1, w => checkWords p n (false :: w) && checkWords p n (true :: w)

theorem checked {p : List Bool → Bool} {n : Nat} {w : List Bool}
    (h : checkWords p n w = true) (v : List Bool) (hv : v.length = n) :
    p (v ++ w) = true := by
  induction n generalizing v w with
  | zero => simp_all [checkWords]
  | succ n ih =>
    have ne : v ≠ [] := by intro e; simp [e] at hv
    obtain ⟨u, b, rfl⟩ : ∃ u b, v = u ++ [b] := ⟨_, _, (List.dropLast_append_getLast ne).symm⟩
    rw [checkWords, Bool.and_eq_true] at h
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.add_right_cancel_iff] at hv
    rw [List.append_assoc]
    cases b
    · exact ih h.1 u hv
    · exact ih h.2 u hv

theorem cut_mem_core {α : Type} {l u v : List α} {a : α}
    (h : (u, a, v) ∈ splits l) : l = u ++ a :: v := by
  obtain ⟨⟨b, i⟩, hi, e⟩ := List.mem_map.mp h
  have hh := List.mem_zipIdx hi
  simp at hh
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  rw [hh.2, ← List.drop_eq_getElem_cons hh.1, List.take_append_drop]

theorem ways_succ_eq_step {k : Nat} {prev : BitTrie Nat}
    (hprev : ∀ v, v.length = 3 * k → ways k v = prev.get 0 v)
    (w : List Bool) (hw : w.length = 3 * (k + 1)) :
    ways (k + 1) w = waysStep prev w := by
  cases w with
  | nil => simp at hw
  | cons a rest =>
    simp only [ways, waysStep]
    congr 1
    apply List.map_congr_left
    rintro ⟨u, b, v⟩ h1
    split
    · rfl
    · congr 1
      apply List.map_congr_left
      rintro ⟨p, c, q⟩ h2
      split
      · have he1 := cut_mem_core h1
        have he2 : v = p ++ c :: q := cut_mem_core h2
        apply hprev
        have hlen : (a :: rest).length = u.length + p.length + q.length + 3 := by
          rw [he1, he2]
          simp only [List.length_cons, List.length_append]
          omega
        simp only [List.length_append]
        omega
      · rfl

theorem jump_flip (t : BitTrie Int) (u v : List Bool) :
    jump t (flip u) (flip v) = jump t u v := by
  have m : flip u ++ false :: true :: flip v = flip (u ++ true :: false :: v) := by
    simp [flip]
  have n : flip u ++ true :: false :: flip v = flip (u ++ false :: true :: v) := by
    simp [flip]
  rw [jump, m, n, fluxOf_flip, fluxOf_flip, jump]
  ring

def rotPair (p : List Bool × List Bool) : List Bool × List Bool :=
  (p.2, flip p.1)

theorem pairScore_rotPair (t : BitTrie Int) (p : List Bool × List Bool) :
    pairScore t (rotPair p).1 (rotPair p).2 = pairScore t p.1 p.2 := by
  rcases p with ⟨u, v⟩
  simp only [rotPair, pairScore]
  rw [jump_flip, add_comm]

theorem pairScore_rotPair_iter (t : BitTrie Int) (k : Nat) (p : List Bool × List Bool) :
    pairScore t ((rotPair^[k] p).1) ((rotPair^[k] p).2) = pairScore t p.1 p.2 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, pairScore_rotPair]

def rot12 : List Bool → List Bool
  | [] => []
  | b :: rest => rest ++ [!b]

private theorem splits_cons {α : Type} (a : α) (l : List α) :
    splits (a :: l) = ([], a, l) :: (splits l).map (fun x => (a :: x.1, x.2.1, x.2.2)) := by
  unfold splits
  rw [List.zipIdx_cons', List.map_cons, List.map_map, List.map_map]
  simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, Function.comp_def, Prod.map,
    id_eq, List.take_succ_cons]

private theorem splits_concat {α : Type} (l : List α) (a : α) :
    splits (l ++ [a]) = (splits l).map (fun x => (x.1, x.2.1, x.2.2 ++ [a])) ++ [(l, a, [])] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.cons_append, splits_cons, splits_cons, ih]
    simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.map_map,
      Function.comp_def]

theorem startSum_rot12 (t : BitTrie Int) (w : List Bool) :
    startSum t (rot12 w) = startSum t w := by
  cases w with
  | nil => rfl
  | cons b rest =>
    unfold startSum rot12
    rw [splits_cons, splits_concat, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_comm]
    congr 1
    · cases b <;> simp [flip]
    · simp only [List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      rintro ⟨u, c, v⟩ _
      cases c <;> simp [flip, List.append_assoc]

theorem startSum_rot12_iter (t : BitTrie Int) (k : Nat) (w : List Bool) :
    startSum t (rot12^[k] w) = startSum t w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, startSum_rot12]

end SierksmaThirteen
